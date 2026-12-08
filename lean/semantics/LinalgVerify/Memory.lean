/-
  Dual-domain memory model for MLIR `memref` views + `bufferization` + `tensor` slices.
  Unlike pointer-only models, every `MemRefView` explicitly tracks `(bufId, offset, sizes, strides)`
  and validates view bounds on every `memref.copy` and `bufferization.materialize_in_destination`.
-/

import LinalgVerify.Values

namespace LinalgVerify

abbrev BufId := Nat
abbrev VarId := Nat

inductive VerifyError where
  | unknownVar (id : VarId)
  | unknownBuffer (id : BufId)
  | typeMismatch (msg : String)
  | shapeMismatch (msg : String)
  | outOfBounds (op : String) (bufId : BufId) (addr : Int) (capacity : Nat)
  deriving Repr, DecidableEq

/-- View metadata for `memref<...>` / `memref<..., strided<[...], offset: ?>>`. -/
structure MemRefView where
  bufId : BufId
  offset : Int
  sizes : List Nat
  strides : List Int
  deriving Repr, DecidableEq

/-- Backing storage buffers mapping buffer IDs to linear arrays of `ElemVal`. -/
abbrev BufferStore := List (BufId × List ElemVal)

namespace BufferStore

def find? (store : BufferStore) (bufId : BufId) : Option (List ElemVal) :=
  match store with
  | [] => none
  | (k, v) :: rest => if k == bufId then some v else find? rest bufId

def update (store : BufferStore) (bufId : BufId) (vals : List ElemVal) : BufferStore :=
  match store with
  | [] => [(bufId, vals)]
  | (k, v) :: rest => if k == bufId then (k, vals) :: rest else (k, v) :: update rest bufId vals

def setAt (xs : List ElemVal) (idx : Nat) (v : ElemVal) : List ElemVal :=
  match xs, idx with
  | [], _ => []
  | _ :: rest, 0 => v :: rest
  | x :: rest, n + 1 => x :: setAt rest n v

end BufferStore

namespace MemRefView

def size1D (v : MemRefView) : Nat :=
  match v.sizes with
  | n :: _ => n
  | [] => 0

def stride1D (v : MemRefView) : Int :=
  match v.strides with
  | s :: _ => s
  | [] => 1

def addrAt1D (v : MemRefView) (k : Nat) : Int :=
  v.offset + (k : Int) * v.stride1D

def subview1D (v : MemRefView) (subOff : Int) (subSize : Nat) (subStride : Int) : MemRefView :=
  { bufId := v.bufId
  , offset := v.offset + subOff * v.stride1D
  , sizes := [subSize]
  , strides := [subStride * v.stride1D] }

/-- Decidable bounds check over every index `k ∈ [0, size1D v)` against `cap`. -/
def checkIndicesBounds (bufId : BufId) (op : String) (v : MemRefView) (cap : Nat) :
    Nat → Except VerifyError Unit
  | 0 => .ok ()
  | k + 1 => do
      checkIndicesBounds bufId op v cap k
      let addr := v.addrAt1D k
      if 0 ≤ addr then
        let u := addr.toNat
        if u < cap then .ok ()
        else .error (.outOfBounds op bufId addr cap)
      else
        .error (.outOfBounds op bufId addr cap)

def checkViewBounds1D (op : String) (store : BufferStore) (v : MemRefView) :
    Except VerifyError (List ElemVal) :=
  match store.find? v.bufId with
  | none => .error (.unknownBuffer v.bufId)
  | some buf =>
      if v.size1D == 0 then
        .ok buf
      else if v.stride1D == 1 && 0 ≤ v.offset && v.offset.toNat + v.size1D ≤ buf.length then
        .ok buf
      else do
        checkIndicesBounds v.bufId op v buf.length v.size1D
        .ok buf

def readSliceAux (buf : List ElemVal) (v : MemRefView) : Nat → List ElemVal
  | 0 => []
  | k + 1 =>
      let u := (v.addrAt1D k).toNat
      let val := match buf[u]? with
        | some x => x
        | none => .i32 0
      readSliceAux buf v k ++ [val]

def readSlice1D (op : String) (store : BufferStore) (v : MemRefView) :
    Except VerifyError (List ElemVal) := do
  let buf ← checkViewBounds1D op store v
  if v.offset == 0 && v.stride1D == 1 && v.size1D == buf.length then
    .ok buf
  else
    .ok (readSliceAux buf v v.size1D)

def writeSliceAux (v : MemRefView) (vals : List ElemVal) : Nat → List ElemVal → List ElemVal
  | 0, cur => cur
  | k + 1, cur =>
      let cur' := writeSliceAux v vals k cur
      let u := (v.addrAt1D k).toNat
      let val := match vals[k]? with
        | some x => x
        | none => .i32 0
      BufferStore.setAt cur' u val

def writeSlice1D (op : String) (store : BufferStore) (v : MemRefView) (vals : List ElemVal) :
    Except VerifyError BufferStore := do
  if vals.length ≠ v.size1D then
    .error (.shapeMismatch s!"{op}: slice length {vals.length} != view size {v.size1D}")
  else
    let buf ← checkViewBounds1D op store v
    if v.offset == 0 && v.stride1D == 1 && v.size1D == buf.length then
      .ok (store.update v.bufId vals)
    else
      .ok (store.update v.bufId (writeSliceAux v vals v.size1D buf))

end MemRefView

end LinalgVerify
