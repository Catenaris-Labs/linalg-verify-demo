/-
  Small-step operational semantics for the Phase 1 MLIR Linalg + Huawei Ascend subset.
  Executes scalar, memref-view, bufferization, linalg, tensor, and `scf.if` statements
  over an explicit `ExecState`, enforcing bounds safety on every memory copy and store.
-/

import LinalgVerify.Syntax
import LinalgVerify.Memory

namespace LinalgVerify

inductive SSAVal where
  | scalar (v : ElemVal)
  | view (v : MemRefView)
  | tensor (t : TensorVal)
  | boolTensor (bs : List Bool)
  deriving Repr, DecidableEq

abbrev Env := List (VarId × SSAVal)

namespace Env

def find? (env : Env) (k : VarId) : Option SSAVal :=
  match env with
  | [] => none
  | (n, v) :: rest => if n == k then some v else find? rest k

def set (env : Env) (k : VarId) (v : SSAVal) : Env :=
  (k, v) :: env

end Env

structure ExecState where
  env : Env
  store : BufferStore
  nextAllocId : Nat := 0
  halted : Bool := false
  deriving Repr

def getInt (env : Env) (k : VarId) : Except VerifyError Int :=
  match env.find? k with
  | some (.scalar (.i32 n)) => .ok n
  | some (.scalar (.i64 n)) => .ok n
  | some (.scalar (.idx n)) => .ok n
  | some _ => .error (.typeMismatch s!"expected int/index for {k}")
  | none => .error (.unknownVar k)

def getIntOp (env : Env) : IntOperand → Except VerifyError Int
  | .lit n => .ok n
  | .var id => getInt env id

def getFVal (env : Env) (k : VarId) : Except VerifyError FVal :=
  match env.find? k with
  | some (.scalar (.f32 v)) => .ok v
  | some _ => .error (.typeMismatch s!"expected f32 for {k}")
  | none => .error (.unknownVar k)

def getBool (env : Env) (k : VarId) : Except VerifyError Bool :=
  match env.find? k with
  | some (.scalar (.bool b)) => .ok b
  | some _ => .error (.typeMismatch s!"expected i1 bool for {k}")
  | none => .error (.unknownVar k)

def getView (env : Env) (k : VarId) : Except VerifyError MemRefView :=
  match env.find? k with
  | some (.view v) => .ok v
  | some _ => .error (.typeMismatch s!"expected memref view for {k}")
  | none => .error (.unknownVar k)

def getTensor (env : Env) (k : VarId) : Except VerifyError TensorVal :=
  match env.find? k with
  | some (.tensor t) => .ok t
  | some _ => .error (.typeMismatch s!"expected tensor for {k}")
  | none => .error (.unknownVar k)

def getBoolTensor (env : Env) (k : VarId) : Except VerifyError (List Bool) :=
  match env.find? k with
  | some (.boolTensor bs) => .ok bs
  | some _ => .error (.typeMismatch s!"expected i1 tensor for {k}")
  | none => .error (.unknownVar k)

def evalScalarBin (op : ScalarBinOp) (a b : Int) : Int :=
  match op with
  | .addi => a + b
  | .subi => a - b
  | .muli => a * b
  | .minsi => if a ≤ b then a else b
  | .maxsi => if a ≥ b then a else b

def elemToFVal : ElemVal → Except VerifyError FVal
  | .f32 v => .ok v
  | _ => .error (.typeMismatch "expected f32 element in tensor")

def mapF32Tensor1 (f : FVal → FVal) (t : TensorVal) : Except VerifyError TensorVal := do
  let rec go : List ElemVal → Except VerifyError (List ElemVal)
    | [] => .ok []
    | x :: xs => do
        let fv ← elemToFVal x
        let rest ← go xs
        .ok (.f32 (f fv) :: rest)
  .ok { shape := t.shape, data := ← go t.data }

def mapF32Tensor2 (f : FVal → FVal → FVal) (a b : TensorVal) : Except VerifyError TensorVal := do
  if a.data.length ≠ b.data.length then
    .error (.shapeMismatch "binary tensor op length mismatch")
  else
    let rec go : List ElemVal → List ElemVal → Except VerifyError (List ElemVal)
      | [], [] => .ok []
      | x :: xs, y :: ys => do
          let fx ← elemToFVal x
          let fy ← elemToFVal y
          let rest ← go xs ys
          .ok (.f32 (f fx fy) :: rest)
      | _, _ => .error (.shapeMismatch "binary tensor op length mismatch")
    .ok { shape := a.shape, data := ← go a.data b.data }

def cmpF32Tensor (pred : CmpFOp) (a b : TensorVal) : Except VerifyError (List Bool) := do
  if a.data.length ≠ b.data.length then
    .error (.shapeMismatch "cmpf tensor length mismatch")
  else
    let f : FVal → FVal → Bool := match pred with
      | .ogt => FVal.cmpOgt
      | .olt => FVal.cmpOlt
      | .une => FVal.cmpUne
    let rec go : List ElemVal → List ElemVal → Except VerifyError (List Bool)
      | [], [] => .ok []
      | x :: xs, y :: ys => do
          let fx ← elemToFVal x
          let fy ← elemToFVal y
          let rest ← go xs ys
          .ok (f fx fy :: rest)
      | _, _ => .error (.shapeMismatch "cmpf tensor length mismatch")
    go a.data b.data

def selectTensor (cs : List Bool) (t f : TensorVal) : Except VerifyError TensorVal := do
  if cs.length ≠ t.data.length || t.data.length ≠ f.data.length then
    .error (.shapeMismatch "select tensor length mismatch")
  else
    let rec go : List Bool → List ElemVal → List ElemVal → List ElemVal
      | [], _, _ | _, [], _ | _, _, [] => []
      | c :: cr, tv :: tr, fv :: fr => (if c then tv else fv) :: go cr tr fr
    .ok { shape := t.shape, data := go cs t.data f.data }

def evalTensorBin (op : TensorBinOp) : FVal → FVal → FVal
  | a, b => match op with
    | .addf => FVal.add a b
    | .subf => FVal.sub a b
    | .mulf => FVal.mul a b
    | .maxnumf => FVal.maxnum a b
    | .minnumf => FVal.minnum a b

def extractSlice1D (t : TensorVal) (off : Int) (len : Nat) (stride : Int) :
    Except VerifyError TensorVal := do
  if off < 0 then
    .error (.outOfBounds "tensor.extract_slice" 999 off t.data.length)
  else if stride ≠ 1 then
    .error (.shapeMismatch "only unit-stride extract_slice supported in Phase 1")
  else if off.toNat + len > t.data.length then
    .error (.outOfBounds "tensor.extract_slice" 999 (off + len) t.data.length)
  else
    let sliced := (t.data.drop off.toNat).take len
    .ok { shape := [len], data := sliced }

def execStmt (st : ExecState) (s : Stmt) : Except VerifyError ExecState :=
  let ⟨env, store, nextAllocId, halted⟩ := st
  match s with
  | .constInt dst v isIdx =>
      let ev := if isIdx then ElemVal.idx v else ElemVal.i32 v
      .ok (ExecState.mk (env.set dst (.scalar ev)) store nextAllocId halted)
  | .constF32 dst v =>
      .ok (ExecState.mk (env.set dst (.scalar (.f32 v))) store nextAllocId halted)
  | .scalarBin dst op l r =>
      match getInt env l, getInt env r with
      | .ok a, .ok b =>
          .ok (ExecState.mk (env.set dst (.scalar (.idx (evalScalarBin op a b)))) store nextAllocId halted)
      | .error e, _ => .error e
      | _, .error e => .error e
  | .cast dst kind src =>
      match getInt env src with
      | .error e => .error e
      | .ok a =>
          let ev := match kind with
            | .sitofp => ElemVal.f32 (FVal.ofInt a)
            | .extsi | .trunci | .indexCast => ElemVal.idx a
          .ok (ExecState.mk (env.set dst (.scalar ev)) store nextAllocId halted)
  | .cmpiSlt dst l r =>
      match getInt env l, getInt env r with
      | .ok a, .ok b =>
          .ok (ExecState.mk (env.set dst (.scalar (.bool (decide (a < b))))) store nextAllocId halted)
      | .error e, _ => .error e
      | _, .error e => .error e
  | .memrefReinterpretCast dst src off size stride =>
      match getView env src, getIntOp env off, getIntOp env stride with
      | .ok v, .ok o, .ok sv =>
          let nv : MemRefView := { bufId := v.bufId, offset := o, sizes := [size], strides := [sv] }
          .ok (ExecState.mk (env.set dst (.view nv)) store nextAllocId halted)
      | .error e, _, _ => .error e
      | _, .error e, _ => .error e
      | _, _, .error e => .error e
  | .memrefAlloc dst size isFloat =>
      let bufId : BufId := 1000 + nextAllocId
      let initVal := if isFloat then ElemVal.f32 FVal.zero else ElemVal.i32 0
      let initBuf := List.replicate size initVal
      let nv : MemRefView := { bufId := bufId, offset := 0, sizes := [size], strides := [1] }
      .ok (ExecState.mk (env.set dst (.view nv)) ((bufId, initBuf) :: store) (nextAllocId + 1) halted)
  | .memrefSubview dst src off size stride =>
      match getView env src, getIntOp env off, getIntOp env size with
      | .ok v, .ok o, .ok sz =>
          if sz < 0 then
            .error (.outOfBounds "memref.subview" v.bufId sz 0)
          else
            .ok (ExecState.mk (env.set dst (.view (v.subview1D o sz.toNat stride))) store nextAllocId halted)
      | .error e, _, _ => .error e
      | _, .error e, _ => .error e
      | _, _, .error e => .error e
  | .memrefCopy src dst =>
      match getView env src, getView env dst with
      | .ok sv, .ok dv =>
          match MemRefView.readSlice1D "memref.copy(src)" store sv with
          | .error e => .error e
          | .ok vals =>
              match MemRefView.writeSlice1D "memref.copy(dst)" store dv vals with
              | .error e => .error e
              | .ok store' => .ok (ExecState.mk env store' nextAllocId halted)
      | .error e, _ => .error e
      | _, .error e => .error e
  | .bufToTensor dst src =>
      match getView env src with
      | .error e => .error e
      | .ok v =>
          match MemRefView.readSlice1D "bufferization.to_tensor" store v with
          | .error e => .error e
          | .ok vals =>
              .ok (ExecState.mk (env.set dst (.tensor { shape := v.sizes, data := vals })) store nextAllocId halted)
  | .tensorEmpty dst size =>
      .ok (ExecState.mk (env.set dst (.tensor { shape := [size], data := List.replicate size (.f32 FVal.zero) })) store nextAllocId halted)
  | .linalgFillMemRef val srcMem =>
      match getView env srcMem, env.find? val with
      | .ok v, some (.scalar ev) =>
          match MemRefView.writeSlice1D "linalg.fill" store v (List.replicate v.size1D ev) with
          | .error e => .error e
          | .ok store' => .ok (ExecState.mk env store' nextAllocId halted)
      | .error e, _ => .error e
      | _, _ => .error (.typeMismatch s!"linalg.fill expected scalar {val}")
  | .linalgFillTensor dst val size =>
      match getFVal env val with
      | .error e => .error e
      | .ok fv =>
          .ok (ExecState.mk (env.set dst (.tensor { shape := [size], data := List.replicate size (.f32 fv) })) store nextAllocId halted)
  | .tensorBin dst op l r =>
      match getTensor env l, getTensor env r with
      | .ok a, .ok b =>
          match mapF32Tensor2 (evalTensorBin op) a b with
          | .error e => .error e
          | .ok res => .ok (ExecState.mk (env.set dst (.tensor res)) store nextAllocId halted)
      | .error e, _ => .error e
      | _, .error e => .error e
  | .tensorAbsF dst src =>
      match getTensor env src with
      | .error e => .error e
      | .ok a =>
          match mapF32Tensor1 FVal.abs a with
          | .error e => .error e
          | .ok res => .ok (ExecState.mk (env.set dst (.tensor res)) store nextAllocId halted)
  | .tensorCmpF dst pred l r =>
      match getTensor env l, getTensor env r with
      | .ok a, .ok b =>
          match cmpF32Tensor pred a b with
          | .error e => .error e
          | .ok bs => .ok (ExecState.mk (env.set dst (.boolTensor bs)) store nextAllocId halted)
      | .error e, _ => .error e
      | _, .error e => .error e
  | .tensorOri dst l r =>
      match getBoolTensor env l, getBoolTensor env r with
      | .ok a, .ok b =>
          if a.length ≠ b.length then
            .error (.shapeMismatch "arith.ori length mismatch")
          else
            .ok (ExecState.mk (env.set dst (.boolTensor (List.zipWith (· || ·) a b))) store nextAllocId halted)
      | .error e, _ => .error e
      | _, .error e => .error e
  | .tensorSelect dst cond tVal fVal =>
      match getBoolTensor env cond, getTensor env tVal, getTensor env fVal with
      | .ok cs, .ok t, .ok f =>
          match selectTensor cs t f with
          | .error e => .error e
          | .ok res => .ok (ExecState.mk (env.set dst (.tensor res)) store nextAllocId halted)
      | .error e, _, _ => .error e
      | _, .error e, _ => .error e
      | _, _, .error e => .error e
  | .scfIf cond body _ =>
      match getBool env cond with
      | .error e => .error e
      | .ok b =>
          if b then
            let rec runBody (cur : ExecState) : List Stmt → Except VerifyError ExecState
              | [] => .ok cur
              | hd :: tl =>
                  let ⟨_, _, _, cHalted⟩ := cur
                  if cHalted then .ok cur
                  else match execStmt cur hd with
                    | .ok nxt => runBody nxt tl
                    | .error e => .error e
            runBody (ExecState.mk env store nextAllocId halted) body
          else
            .ok (ExecState.mk env store nextAllocId halted)
  | .tensorExtractSlice dst src off size stride =>
      match getTensor env src, getIntOp env off, getIntOp env size with
      | .ok t, .ok o, .ok sz =>
          if sz < 0 then
            .error (.outOfBounds "tensor.extract_slice" 999 sz t.data.length)
          else
            match extractSlice1D t o sz.toNat stride with
            | .error e => .error e
            | .ok res => .ok (ExecState.mk (env.set dst (.tensor res)) store nextAllocId halted)
      | .error e, _, _ => .error e
      | _, .error e, _ => .error e
      | _, _, .error e => .error e
  | .bufMaterialize srcTensor dstMem =>
      match getTensor env srcTensor, getView env dstMem with
      | .ok t, .ok dv =>
          match MemRefView.writeSlice1D "bufferization.materialize_in_destination" store dv t.data with
          | .error e => .error e
          | .ok store' => .ok (ExecState.mk env store' nextAllocId halted)
      | .error e, _ => .error e
      | _, .error e => .error e
  | .ret =>
      .ok (ExecState.mk env store nextAllocId true)

def execStmts (st : ExecState) : List Stmt → Except VerifyError ExecState
  | [] => .ok st
  | s :: rest =>
      let ⟨_, _, _, halted⟩ := st
      if halted then .ok st
      else match execStmt st s with
        | .error e => .error e
        | .ok st' => execStmts st' rest

/-- Run a single kernel launch given an initial argument environment and buffer store. -/
def runKernel (k : KernelFunc) (initEnv : Env) (initStore : BufferStore) :
    Except VerifyError BufferStore := do
  let st ← execStmts { env := initEnv, store := initStore } k.body
  .ok st.store

end LinalgVerify
