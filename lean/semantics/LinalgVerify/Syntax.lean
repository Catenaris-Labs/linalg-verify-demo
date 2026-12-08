/-
  Abstract Syntax Tree (AST) for the Phase 1 MLIR Linalg + Huawei Ascend Dialect Subset.
  Aligns directly with `func`, `arith`, `math`, `memref`, `tensor`, `bufferization`,
  `linalg`, and `scf` ops emitted by Huawei Ascend FlagTree `triton-to-linalg`.
-/

import LinalgVerify.Values
import LinalgVerify.Memory

namespace LinalgVerify

inductive ScalarBinOp where
  | addi | subi | muli | minsi | maxsi
  deriving Repr, DecidableEq

inductive TensorBinOp where
  | addf | subf | mulf | maxnumf | minnumf
  deriving Repr, DecidableEq

inductive CmpFOp where
  | ogt | olt | une
  deriving Repr, DecidableEq

inductive CastKind where
  | extsi | trunci | indexCast | sitofp
  deriving Repr, DecidableEq

structure HuaweiAttrs where
  syncBlockLockArgIdx : Option Nat := none
  workspaceArgIdx : Option Nat := none
  mixMode : Option String := none
  parallelMode : Option String := none
  globalKernel : Option String := none
  deriving Repr, DecidableEq

inductive IntOperand where
  | var (id : VarId)
  | lit (val : Int)
  deriving Repr, DecidableEq

inductive Stmt where
  | constInt (dst : VarId) (val : Int) (isIndex : Bool)
  | constF32 (dst : VarId) (val : FVal)
  | scalarBin (dst : VarId) (op : ScalarBinOp) (lhs rhs : VarId)
  | cast (dst : VarId) (kind : CastKind) (src : VarId)
  | cmpiSlt (dst : VarId) (lhs rhs : VarId)
  | memrefReinterpretCast (dst : VarId) (src : VarId) (offset : IntOperand) (size : Nat) (stride : IntOperand)
  | memrefAlloc (dst : VarId) (size : Nat) (isFloat : Bool)
  | memrefSubview (dst : VarId) (src : VarId) (offset size : IntOperand) (stride : Nat)
  | memrefCopy (src dst : VarId)
  | bufToTensor (dst : VarId) (src : VarId)
  | tensorEmpty (dst : VarId) (size : Nat)
  | linalgFillMemRef (val srcMem : VarId)
  | linalgFillTensor (dst val : VarId) (size : Nat)
  | tensorBin (dst : VarId) (op : TensorBinOp) (lhs rhs : VarId)
  | tensorAbsF (dst src : VarId)
  | tensorCmpF (dst : VarId) (pred : CmpFOp) (lhs rhs : VarId)
  | tensorOri (dst lhs rhs : VarId)
  | tensorSelect (dst cond tVal fVal : VarId)
  | scfIf (cond : VarId) (thenBody : List Stmt) (unlikely : Bool)
  | tensorExtractSlice (dst src : VarId) (offset size : IntOperand) (stride : Nat)
  | bufMaterialize (srcTensor dstMem : VarId)
  | ret
  deriving Repr

inductive ParamKind where
  | memref (dtype : String) (divisibility : Option Nat) (tensorKind : Option Nat)
  | scalarI32
  | scalarF32
  deriving Repr, DecidableEq

structure ParamSpec where
  name : String
  kind : ParamKind
  deriving Repr, DecidableEq

structure KernelFunc where
  name : String
  params : List ParamSpec
  attrs : HuaweiAttrs
  body : List Stmt
  deriving Repr

end LinalgVerify
