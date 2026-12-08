"""Parser for MLIR Linalg text emitted by Huawei Ascend FlagTree (`triton-to-linalg`)."""
from __future__ import annotations

from dataclasses import dataclass, field
import re
from typing import Dict, List, Optional


class UnsupportedMLIRError(ValueError):
    """Raised when an MLIR file contains an unsupported dialect op or syntax construct."""


@dataclass(frozen=True)
class HuaweiAttrs:
    sync_block_lock_arg_idx: Optional[int] = None
    workspace_arg_idx: Optional[int] = None
    mix_mode: Optional[str] = None
    parallel_mode: Optional[str] = None
    global_kernel: Optional[str] = None


@dataclass(frozen=True)
class ParamSpec:
    name: str
    raw_type: str
    is_memref: bool
    dtype: str
    divisibility: Optional[int] = None
    tensor_kind: Optional[int] = None


@dataclass(frozen=True)
class Stmt:
    op: str
    dst: Optional[str] = None
    args: Dict[str, object] = field(default_factory=dict)
    line: int = 0


@dataclass
class KernelFunc:
    name: str
    params: List[ParamSpec]
    attrs: HuaweiAttrs
    body: List[Stmt]
    dialects_used: List[str]


_FUNC_HEADER_RE = re.compile(
    r"^func\.func\s+@(?P<name>[A-Za-z_][A-Za-z0-9_]*)\((?P<params>.*)\)\s*(?:attributes\s*\{(?P<attrs>[^}]*)\}\s*)?\{\s*$"
)
_CONST_RE = re.compile(
    r"^(?P<dst>%[A-Za-z0-9_]+)\s*=\s*arith\.constant\s+(?P<lit>[-+0-9eE.]+)\s*:\s*(?P<ty>[A-Za-z0-9_]+)\s*$"
)
_BIN_RE = re.compile(
    r"^(?P<dst>%[A-Za-z0-9_]+)\s*=\s*(?P<op>(?:arith|math)\.[a-z_]+)\s+(?P<lhs>%[A-Za-z0-9_]+)(?:,\s*(?P<rhs>%[A-Za-z0-9_]+))?\s*:\s*(?P<ty>.+?)\s*$"
)
_CMP_RE = re.compile(
    r"^(?P<dst>%[A-Za-z0-9_]+)\s*=\s*arith\.(?P<op>cmpi|cmpf)\s+(?P<pred>[a-z]+),\s*(?P<lhs>%[A-Za-z0-9_]+),\s*(?P<rhs>%[A-Za-z0-9_]+)\s*:\s*(?P<ty>.+?)\s*$"
)
_SELECT_RE = re.compile(
    r"^(?P<dst>%[A-Za-z0-9_]+)\s*=\s*arith\.select\s+(?P<cond>%[A-Za-z0-9_]+),\s*(?P<t>%[A-Za-z0-9_]+),\s*(?P<f>%[A-Za-z0-9_]+)\s*:\s*(?P<ty>.+?)\s*$"
)
_CAST_RE = re.compile(
    r"^(?P<dst>%[A-Za-z0-9_]+)\s*=\s*arith\.(?P<op>extsi|trunci|index_cast|sitofp)\s+(?P<src>%[A-Za-z0-9_]+)\s*:\s*(?P<src_ty>\S+)\s+to\s+(?P<dst_ty>\S+)\s*$"
)
_REINTERPRET_RE = re.compile(
    r"^(?P<dst>%[A-Za-z0-9_]+)\s*=\s*memref\.reinterpret_cast\s+(?P<src>%[A-Za-z0-9_]+)\s+to\s+"
    r"offset:\s*\[(?P<off>%[A-Za-z0-9_]+|-?\d+)\],\s*"
    r"sizes:\s*\[(?P<size>\d+)\],\s*"
    r"strides:\s*\[(?P<stride>%[A-Za-z0-9_]+|-?\d+)\]\s*:\s*(?P<ty>.+?)\s*$"
)
_ALLOC_RE = re.compile(
    r"^(?P<dst>%[A-Za-z0-9_]+)\s*=\s*memref\.alloc\(\)\s*:\s*memref<(?P<size>\d+)x(?P<dtype>f32|i32|i64|i8)>\s*$"
)
_SUBVIEW_RE = re.compile(
    r"^(?P<dst>%[A-Za-z0-9_]+)\s*=\s*memref\.subview\s+(?P<src>%[A-Za-z0-9_]+)"
    r"\[(?P<off>%[A-Za-z0-9_]+|-?\d+)\]\s*\[(?P<size>%[A-Za-z0-9_]+|-?\d+)\]\s*\[(?P<stride>\d+)\]\s*:\s*(?P<ty>.+?)\s*$"
)
_COPY_RE = re.compile(
    r"^memref\.copy\s+(?P<src>%[A-Za-z0-9_]+),\s*(?P<dst>%[A-Za-z0-9_]+)\s*:\s*(?P<ty>.+?)\s*$"
)
_TO_TENSOR_RE = re.compile(
    r"^(?P<dst>%[A-Za-z0-9_]+)\s*=\s*bufferization\.to_tensor\s+(?P<src>%[A-Za-z0-9_]+)(?:\s+restrict)?(?:\s+writable)?\s*:\s*(?P<ty>.+?)\s*$"
)
_TENSOR_EMPTY_RE = re.compile(
    r"^(?P<dst>%[A-Za-z0-9_]+)\s*=\s*tensor\.empty\(\)\s*:\s*tensor<(?P<size>\d+)x(?P<dtype>f32|i32|i64)>\s*$"
)
_LINALG_FILL_TENSOR_RE = re.compile(
    r"^(?P<dst>%[A-Za-z0-9_]+)\s*=\s*linalg\.fill\s+ins\((?P<val>%[A-Za-z0-9_]+)\s*:\s*(?P<vty>\S+)\)\s+"
    r"outs\((?P<out>%[A-Za-z0-9_]+)\s*:\s*tensor<(?P<size>\d+)x(?P<dtype>f32|i32|i64)>\)\s*->\s*(?P<rty>\S+)\s*$"
)
_LINALG_FILL_MEMREF_RE = re.compile(
    r"^linalg\.fill\s+ins\((?P<val>%[A-Za-z0-9_]+)\s*:\s*(?P<vty>\S+)\)\s+"
    r"outs\((?P<out>%[A-Za-z0-9_]+)\s*:\s*memref<(?P<size>\d+)x(?P<dtype>f32|i32|i64)>\)\s*$"
)
_EXTRACT_SLICE_RE = re.compile(
    r"^(?P<dst>%[A-Za-z0-9_]+)\s*=\s*tensor\.extract_slice\s+(?P<src>%[A-Za-z0-9_]+)"
    r"\[(?P<off>%[A-Za-z0-9_]+|-?\d+)\]\s*\[(?P<size>%[A-Za-z0-9_]+|-?\d+)\]\s*\[(?P<stride>\d+)\]\s*:\s*(?P<ty>.+?)\s*$"
)
_MATERIALIZE_RE = re.compile(
    r"^bufferization\.materialize_in_destination\s+(?P<src>%[A-Za-z0-9_]+)\s+in(?:\s+writable)?\s+(?P<dst>%[A-Za-z0-9_]+)\s*:\s*(?P<ty>.+?)\s*$"
)
_SCF_IF_RE = re.compile(r"^scf\.if\s+(?P<cond>%[A-Za-z0-9_]+)\s*\{\s*$")
_SCF_END_RE = re.compile(r"^\}(?:\s*\{(?P<attrs>[^}]*)\})?\s*$")


def _split_params(raw: str) -> List[str]:
    parts: List[str] = []
    cur: List[str] = []
    depth = 0
    for ch in raw:
        if ch in "{[<":
            depth += 1
        elif ch in "}]>":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            item = "".join(cur).strip()
            if item:
                parts.append(item)
            cur = []
            continue
        cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        parts.append(tail)
    return parts


def _parse_params(raw: str) -> List[ParamSpec]:
    params: List[ParamSpec] = []
    for item in _split_params(raw):
        m = re.match(r"^(?P<name>%[A-Za-z0-9_]+)\s*:\s*(?P<rest>.+)$", item)
        if not m:
            raise UnsupportedMLIRError(f"Malformed function parameter: {item}")
        name = m.group("name")
        rest = m.group("rest")
        div_m = re.search(r"tt\.divisibility\s*=\s*(\d+)", rest)
        tk_m = re.search(r"tt\.tensor_kind\s*=\s*(\d+)", rest)
        ty = re.sub(r"\s*\{[^}]*\}\s*$", "", rest).strip()
        is_memref = ty.startswith("memref<")
        dtype = ty
        if is_memref:
            dm = re.search(r"x(f32|i32|i64|i8)>", ty)
            if dm:
                dtype = dm.group(1)
        params.append(
            ParamSpec(
                name=name,
                raw_type=ty,
                is_memref=is_memref,
                dtype=dtype,
                divisibility=int(div_m.group(1)) if div_m else None,
                tensor_kind=int(tk_m.group(1)) if tk_m else None,
            )
        )
    return params


def _parse_attrs(raw: Optional[str]) -> HuaweiAttrs:
    if not raw:
        return HuaweiAttrs()
    def _int_attr(k: str) -> Optional[int]:
        m = re.search(rf"{k}\s*=\s*(\d+)", raw)
        return int(m.group(1)) if m else None
    def _str_attr(k: str) -> Optional[str]:
        m = re.search(rf'{k}\s*=\s*"([^"]+)"', raw)
        return m.group(1) if m else None
    return HuaweiAttrs(
        sync_block_lock_arg_idx=_int_attr("SyncBlockLockArgIdx"),
        workspace_arg_idx=_int_attr("WorkspaceArgIdx"),
        mix_mode=_str_attr("mix_mode"),
        parallel_mode=_str_attr("parallel_mode"),
        global_kernel=_str_attr("global_kernel"),
    )


def _parse_stmts(lines: List[str], start_idx: int, dialects: set) -> tuple[List[Stmt], int, Optional[str]]:
    stmts: List[Stmt] = []
    i = start_idx
    while i < len(lines):
        raw = lines[i]
        line = raw.strip()
        lineno = i + 1
        i += 1
        if not line or line.startswith("//"):
            continue
        if m := _SCF_END_RE.match(line):
            return stmts, i, m.group("attrs")
        if line == "return":
            dialects.add("func")
            stmts.append(Stmt(op="return", line=lineno))
            continue
        if m := _SCF_IF_RE.match(line):
            dialects.add("scf")
            body, i, end_attrs = _parse_stmts(lines, i, dialects)
            unlikely = bool(end_attrs and "hivm.unlikely_condition" in end_attrs)
            if unlikely:
                dialects.add("hivm")
            stmts.append(Stmt(op="scf.if", args={"cond": m.group("cond"), "then": body, "unlikely": unlikely}, line=lineno))
            continue
        if m := _CONST_RE.match(line):
            dialects.add("arith")
            ty = m.group("ty")
            lit = m.group("lit")
            val: object = float(lit) if ty == "f32" else int(lit)
            stmts.append(Stmt(op="arith.constant", dst=m.group("dst"), args={"value": val, "dtype": ty}, line=lineno))
            continue
        if m := _CAST_RE.match(line):
            dialects.add("arith")
            stmts.append(Stmt(op=f"arith.{m.group('op')}", dst=m.group("dst"), args={"src": m.group("src"), "src_ty": m.group("src_ty"), "dst_ty": m.group("dst_ty")}, line=lineno))
            continue
        if m := _CMP_RE.match(line):
            dialects.add("arith")
            stmts.append(Stmt(op=f"arith.{m.group('op')}", dst=m.group("dst"), args={"pred": m.group("pred"), "lhs": m.group("lhs"), "rhs": m.group("rhs"), "dtype": m.group("ty")}, line=lineno))
            continue
        if m := _SELECT_RE.match(line):
            dialects.add("arith")
            stmts.append(Stmt(op="arith.select", dst=m.group("dst"), args={"cond": m.group("cond"), "t": m.group("t"), "f": m.group("f"), "dtype": m.group("ty")}, line=lineno))
            continue
        if m := _BIN_RE.match(line):
            op = m.group("op")
            dialects.add(op.split(".")[0])
            if m.group("rhs") is None:
                op_args: Dict[str, object] = {"src": m.group("lhs"), "dtype": m.group("ty")}
            else:
                op_args = {"lhs": m.group("lhs"), "rhs": m.group("rhs"), "dtype": m.group("ty")}
            stmts.append(Stmt(op=op, dst=m.group("dst"), args=op_args, line=lineno))
            continue
        if m := _REINTERPRET_RE.match(line):
            dialects.add("memref")
            stmts.append(Stmt(op="memref.reinterpret_cast", dst=m.group("dst"), args={"src": m.group("src"), "offset": m.group("off"), "size": int(m.group("size")), "stride": m.group("stride"), "dtype": m.group("ty")}, line=lineno))
            continue
        if m := _ALLOC_RE.match(line):
            dialects.add("memref")
            stmts.append(Stmt(op="memref.alloc", dst=m.group("dst"), args={"size": int(m.group("size")), "dtype": m.group("dtype")}, line=lineno))
            continue
        if m := _SUBVIEW_RE.match(line):
            dialects.add("memref")
            stmts.append(Stmt(op="memref.subview", dst=m.group("dst"), args={"src": m.group("src"), "offset": m.group("off"), "size": m.group("size"), "stride": int(m.group("stride"))}, line=lineno))
            continue
        if m := _COPY_RE.match(line):
            dialects.add("memref")
            stmts.append(Stmt(op="memref.copy", args={"src": m.group("src"), "dst": m.group("dst")}, line=lineno))
            continue
        if m := _TO_TENSOR_RE.match(line):
            dialects.add("bufferization")
            stmts.append(Stmt(op="bufferization.to_tensor", dst=m.group("dst"), args={"src": m.group("src"), "dtype": m.group("ty")}, line=lineno))
            continue
        if m := _TENSOR_EMPTY_RE.match(line):
            dialects.add("tensor")
            stmts.append(Stmt(op="tensor.empty", dst=m.group("dst"), args={"size": int(m.group("size")), "dtype": m.group("dtype")}, line=lineno))
            continue
        if m := _LINALG_FILL_TENSOR_RE.match(line):
            dialects.add("linalg")
            stmts.append(Stmt(op="linalg.fill_tensor", dst=m.group("dst"), args={"val": m.group("val"), "out": m.group("out"), "size": int(m.group("size")), "dtype": m.group("dtype")}, line=lineno))
            continue
        if m := _LINALG_FILL_MEMREF_RE.match(line):
            dialects.add("linalg")
            stmts.append(Stmt(op="linalg.fill_memref", args={"val": m.group("val"), "out": m.group("out"), "size": int(m.group("size")), "dtype": m.group("dtype")}, line=lineno))
            continue
        if m := _EXTRACT_SLICE_RE.match(line):
            dialects.add("tensor")
            stmts.append(Stmt(op="tensor.extract_slice", dst=m.group("dst"), args={"src": m.group("src"), "offset": m.group("off"), "size": m.group("size"), "stride": int(m.group("stride"))}, line=lineno))
            continue
        if m := _MATERIALIZE_RE.match(line):
            dialects.add("bufferization")
            stmts.append(Stmt(op="bufferization.materialize_in_destination", args={"src": m.group("src"), "dst": m.group("dst")}, line=lineno))
            continue
        raise UnsupportedMLIRError(f"Unsupported MLIR op at line {lineno}: {line}")
    return stmts, i, None


def parse_linalg_mlir(text: str) -> KernelFunc:
    """Parse a Huawei Ascend MLIR Linalg module containing one `func.func`."""
    lines = text.splitlines()
    dialects: set = set()
    i = 0
    while i < len(lines):
        line = lines[i].strip()
        i += 1
        if not line or line in {"module {", "}"} or line.startswith("//"):
            continue
        if m := _FUNC_HEADER_RE.match(line):
            dialects.add("func")
            params = _parse_params(m.group("params"))
            attrs = _parse_attrs(m.group("attrs"))
            body, _, _ = _parse_stmts(lines, i, dialects)
            return KernelFunc(
                name=m.group("name"),
                params=params,
                attrs=attrs,
                body=body,
                dialects_used=sorted(dialects),
            )
    raise UnsupportedMLIRError("No `func.func` found in MLIR module")
