/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import GeneratedLean.SpqrAtoms
import LibsignalBinary.Proofs.Protocol.CodecsProst1
import ProofLib.VDec
import GeneratedLean.VDec.SpqrProstEncodeVarintDecomp

/-!
# SPQR v1.6.0 `encode_varint` Pre-Reserved (`LibsignalBinary.Proofs.Spqr.ProtoVarint`)

Exports pure LEB128 helpers and proves the `0-sorry` pre-reserved `AbiCallOk` contract
`prost_encode_varint_cap_atom_ok` (`prostEncodeVarintCapSpec`) via `ProofLib.VDec`
(`SpqrProstEncodeVarintDecomp`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoVarint

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit Reaches StackBelow regsOwn
  pure_sepConj_elim_left pure_sepConj_intro_left ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeVarintAux
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  encodeVarintAtom SpqrByteVecCapOwn prostEncodeVarintCapSpec
)

/-! ## 1. Pure LEB128 BitVector & `Proto.encodeVarint` Unfolding Lemmas -/

theorem bv_shr_shr (v : BitVec 64) (a b : Nat) :
    (v >>> a) >>> b = v >>> (a + b) :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.bv_shr_shr v a b

theorem shr7_lt_80_iff (v : BitVec 64) : (v >>> 7) < 0x80#64 ↔ v < 0x4000#64 :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.shr7_lt_80_iff v

theorem shr14_lt_80_iff (v : BitVec 64) : (v >>> 14) < 0x80#64 ↔ v < 0x200000#64 :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.shr14_lt_80_iff v

theorem shr_lt_80_iff_next_zero (v : BitVec 64) (k : Nat) (hk : k + 7 ≤ 63) :
    (v >>> k) < 0x80#64 ↔ (v >>> (k + 7)) = 0#64 :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.shr_lt_80_iff_next_zero v k hk

theorem shr56_lt_80_iff_msb_false (v : BitVec 64) :
    (v >>> 56) < 0x80#64 ↔ v.getLsbD 63 = false :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.shr56_lt_80_iff_msb_false v

theorem cont_w0_eq (v : BitVec 64) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 v) ||| 18446743528248704896#64))) =
      (v.truncate 8 ||| 0x80#8) :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.cont_w0_eq v

theorem cont_w32_shr_eq (v : BitVec 64) (k : Nat) (hk : k + 8 ≤ 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 v) >>> k))
      else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
        BitVec.zeroExtend 64 ((BitVec.truncate 32 v).sshiftRight k)
      else BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 v) >>> k &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 (32 - k) - 1))))) ||| 18446743528248704896#64))) =
      ((v >>> k).truncate 8 ||| 0x80#8) :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.cont_w32_shr_eq v k hk

theorem lsr64_ubfm_eq (v : BitVec 64) (k : Nat) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then v >>> k
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then v.sshiftRight k
     else v >>> k &&& BitVec.ofNat 64 (Nat.shiftLeft 1 (64 - k) - 1)) = v >>> k := rfl

theorem cont_x64_shr_eq (v : BitVec 64) (k : Nat) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (v >>> k)) ||| 18446743528248704896#64))) =
      ((v >>> k).truncate 8 ||| 0x80#8) :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.cont_x64_shr_eq v k

theorem byte9_msb_true_eq (v : BitVec 64) (hmsb : v.getLsbD 63 = true) :
    (v >>> 56).truncate 8 = ((v >>> 56).truncate 8 ||| 0x80#8) :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.byte9_msb_true_eq v hmsb

theorem shr63_of_msb_true (v : BitVec 64) (hmsb : v.getLsbD 63 = true) :
    v >>> 63 = 1#64 :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.shr63_of_msb_true v hmsb

theorem encodeVarint_len_pos (v : BitVec 64) : 1 ≤ (encodeVarint v).length :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.encodeVarint_len_pos v

theorem encodeVarint_len_le_10 (v : BitVec 64) : (encodeVarint v).length ≤ 10 :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.encodeVarint_len_le_10 v

theorem encodeVarint_1 {v : BitVec 64} (h : v < 0x80#64) :
    encodeVarint v = [v.truncate 8] :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.encodeVarint_1 h

theorem encodeVarint_step {f : Nat} {v : BitVec 64} (h : ¬ v < 0x80#64) :
    encodeVarintAux (f + 1) v = (v.truncate 8 ||| 0x80#8) :: encodeVarintAux f (v >>> 7) :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.encodeVarint_step h

theorem encodeVarint_term {f : Nat} {v : BitVec 64} (h : v < 0x80#64) :
    encodeVarintAux (f + 1) v = [v.truncate 8] :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.encodeVarint_term h

theorem hs_4000_iff (v : BitVec 64) : ¬ v < 0x4000#64 ↔ ¬ (v >>> 7) < 0x80#64 :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.hs_4000_iff v

theorem hs_200000_iff (v : BitVec 64) : ¬ v < 0x200000#64 ↔ ¬ (v >>> 14) < 0x80#64 :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.hs_200000_iff v

theorem rem_pos (f : Nat) (x : BitVec 64) : 1 ≤ (encodeVarintAux f x).length :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.rem_pos f x

/-! ## 2. Framing Helpers & Clone Transfer (`prost_encode_varint_cap_atom_ok`) -/

theorem bv64_cap_ne_len {cap n : Nat} (hlt : n < cap) (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == BitVec.ofNat 64 n) = true → False :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.bv64_cap_ne_len hlt hcap

theorem bv64_ofNat_add_one {n : Nat} (hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.bv64_ofNat_add_one hn

theorem store_byte_merge (bufPtr : BitVec 64) (cur : List (BitVec 8)) (b : BitVec 8)
    (hbd : bufPtr.toNat + (cur.length + 1) ≤ 2 ^ 64) :
    (ptsTo bufPtr .full cur ∗ ptsTo (bufPtr + BitVec.ofNat 64 cur.length) .full [b]) =
      ptsTo bufPtr .full (cur ++ [b]) :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.store_byte_merge bufPtr cur b hbd

/-- Permute the spatial frame after `ctx ∗ regsOwn r`, unifying `r` directly with the goal's
    concrete `MachineRegs` record before elaborating subgoals. -/
theorem reaches_perm_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ Q_rest) post)
    (hperm : rest ⊢ Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.reaches_perm_from_2nd h hperm

theorem swap_past_ctx_regs (P ctx : SepProp) (r : MachineRegs) (rest : SepProp) :
    (P ∗ ctx ∗ regsOwn r ∗ rest) = (ctx ∗ regsOwn r ∗ P ∗ rest) :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.swap_past_ctx_regs P ctx r rest

/-- Saved-register invariant inside `encode_varint` (`sp = rb.sp - 48#64`, `x21..x28, d8..d15` preserved). -/
@[expose] def EncVarintSavedRegs (rb rCur : MachineRegs) : Prop :=
  rCur.sp = rb.sp - 48#64 ∧
  CalleeSavedPreserved { rb with
    sp := rb.sp - 48#64, x19 := rCur.x19, x20 := rCur.x20, x29 := rCur.x29 } rCur

theorem encVarintSavedRegs_step {rb rCur rNext : MachineRegs}
    (hs : EncVarintSavedRegs rb rCur)
    (hsp : rNext.sp = rb.sp - 48#64 := by rfl)
    (hnext : CalleeSavedPreserved
      { rCur with x19 := rNext.x19, x20 := rNext.x20, x29 := rNext.x29, sp := rNext.sp } rNext := by exact {}) :
    EncVarintSavedRegs rb rNext :=
  LibsignalBinary.Proofs.Protocol.CodecsProst1.encVarintSavedRegs_step hs hsp hnext

theorem encVarintSavedRegs_call {rb rCur rNext : MachineRegs}
    (hs : EncVarintSavedRegs rb rCur) (hcall : CalleeSavedPreserved rCur rNext) :
    EncVarintSavedRegs rb rNext :=
  encVarintSavedRegs_step hs (hcall.sp_eq.trans hs.1)
    { x19_eq := rfl, x20_eq := rfl,
      x21_eq := hcall.x21_eq, x22_eq := hcall.x22_eq,
      x23_eq := hcall.x23_eq, x24_eq := hcall.x24_eq,
      x25_eq := hcall.x25_eq, x26_eq := hcall.x26_eq,
      x27_eq := hcall.x27_eq, x28_eq := hcall.x28_eq,
      x29_eq := rfl, sp_eq := rfl,
      d8_eq := hcall.d8_eq, d9_eq := hcall.d9_eq,
      d10_eq := hcall.d10_eq, d11_eq := hcall.d11_eq,
      d12_eq := hcall.d12_eq, d13_eq := hcall.d13_eq,
      d14_eq := hcall.d14_eq, d15_eq := hcall.d15_eq }

@[expose] def EncVarintStackFrame (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 48#64) subStack ∗
  ptsToUninit (rb.sp - 48#64) 16 ∗
  ptsTo (rb.sp - 48#64 + 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 48#64 + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private def evDeadBids : List Nat := [4, 8, 12, 16, 22, 23, 31, 33, 35, 38]
private abbrev evIR : VDec.IR.IRFn :=
  GeneratedLean.VDec.SpqrProstEncodeVarintDecomp.spqrProstEncodeVarintIR.markDeadBlocks evDeadBids
private def evCallees (pl : LinkPlacement) : VDec.IR.CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl
    GeneratedLean.VDec.SpqrProstEncodeVarintDecomp.spqrProstEncodeVarintMachCFG.symSigs
    [fun _ => False]

private theorem ev_uninit_split1 (bufPtr : BitVec 64) (n cap : Nat) (hlt : n < cap) (hcap : cap < 2 ^ 63) :
    ptsToUninit (bufPtr + BitVec.ofNat 64 n) (cap - n) =
      (ptsToUninit (bufPtr + BitVec.ofNat 64 n) 1 ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (n + 1)) (cap - (n + 1))) := by
  rw [show cap - n = 1 + (cap - (n + 1)) by omega,
    ptsToUninit_add (addr := bufPtr + BitVec.ofNat 64 n) (m := 1) (n := cap - (n + 1)) (by omega),
    BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ev_trunc_or80_32 (x : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (x ||| 0xffffff80#32)) =
      x.truncate 8 ||| 0x80#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, hi, decide_true, Bool.true_and, show i < 64 by omega]
  rcases (by omega : i < 7 ∨ i = 7) with h7 | rfl
  · have h1 : (0xffffff80#32 : BitVec 32).getLsbD i = false := by
      simp [BitVec.getLsbD_ofNat]; interval_cases i <;> decide
    have h2 : (0x80#8 : BitVec 8).getLsbD i = false := by
      simp [BitVec.getLsbD_ofNat]; interval_cases i <;> decide
    simp [h1, h2]
  · simp

private theorem ev_lsr32_trunc8 (v : BitVec 64) (k : Nat) (hk : k + 8 ≤ 32) :
    (BitVec.truncate 32 v >>> k).truncate 8 = (v >>> k).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    hi, decide_true, Bool.true_and, show k + i < 32 by omega]

private theorem ev_trunc_or80_64 (x : BitVec 64) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 x ||| 0xffffff80#32)) =
      x.truncate 8 ||| 0x80#8 := by
  rw [ev_trunc_or80_32]; simp [BitVec.truncate_eq_setWidth]

private theorem ev_trunc_or80_lsr32 (v : BitVec 64) (k : Nat) (hk : k + 8 ≤ 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 ((BitVec.truncate 32 v >>> k) ||| 0xffffff80#32)) =
      (v >>> k).truncate 8 ||| 0x80#8 := by
  rw [ev_trunc_or80_32, ev_lsr32_trunc8 v k hk]

set_option hygiene false in
local macro "ev_emit" "(" cur:term "," b:term "," hlt:term "," hbr:ident ")" : tactic =>
  `(tactic| (
    ir_enter; ir_steps; ir_branch hcap
    · exfalso; simp only [beq_iff_eq] at hcap
      have := congrArg BitVec.toNat hcap
      have hlt_c : ($cur).length < cap := $hlt
      change cap % 2 ^ 64 = ($cur).length % 2 ^ 64 at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
    ir_sep_rw [ev_uninit_split1 bufPtr ($cur).length cap $hlt hcap63]; ir_enter; ir_steps
    try rw [ev_trunc_or80_lsr32 val _ (by decide)]
    try rw [ev_trunc_or80_64]
    have hlt_c' : ($cur).length < cap := $hlt
    have hadd_c : BitVec.ofNat 64 ($cur).length + 1#64 = BitVec.ofNat 64 ($cur ++ [$b]).length := by
      rw [bv64_ofNat_add_one (by omega)]; simp
    rw [hadd_c, show ($cur).length + 1 = ($cur ++ [$b]).length by simp]
    ir_branch $hbr <;> ir_sep_rw [hstep_byte $cur $b $hlt]))

theorem prost_encode_varint_cap_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded encodeVarintAtom pl) :
    AbiCallOk onExit (pl.atomAddr encodeVarintAtom.id) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) := by
  have hlive : (GeneratedLean.VDec.SpqrProstEncodeVarintDecomp.spqrProstEncodeVarintMachCFG.markDeadBlocks
      evDeadBids).liveCallOffsets = [] := by decide
  have hcallees : VDec.Lift.CalleeAbiEnvOn onExit encodeVarintAtom pl ctx 0
      GeneratedLean.VDec.SpqrProstEncodeVarintDecomp.spqrProstEncodeVarintMachCFG.symSigs (evCallees pl)
      (fun off => off ∈ (GeneratedLean.VDec.SpqrProstEncodeVarintDecomp.spqrProstEncodeVarintMachCFG.markDeadBlocks
        evDeadBids).liveCallOffsets)
      GeneratedLean.VDec.SpqrProstEncodeVarintDecomp.spqrProstEncodeVarintMachCFG.sretSyms := by
    rw [hlive]
    exact VDec.Lift.calleeAbiEnvOn_ofEntries
      (VDec.Lift.calleeEntriesOkOn_cons
        (VDec.Lift.calleeEntryOkOn_abi_atom_atOffsets [] (symId := 0)
          (calleeId := LibsignalBinary.Generated.Spqr.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs9vWyNfiRYgx_4spqrAtomId)
          (argCount := 5) (retCount := 0) rfl (fun _ h => by simp at h)
          (fun _ h => False.elim h) (fun _ _ ho _ _ => by simp at ho))
        VDec.Lift.calleeEntriesOkOn_nil)
  refine VDec.Lift.liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_deadBlocks encodeVarintAtom
    GeneratedLean.VDec.SpqrProstEncodeVarintDecomp.spqrProstEncodeVarintMachCFG
    GeneratedLean.VDec.SpqrProstEncodeVarintDecomp.spqrProstEncodeVarintHints
    GeneratedLean.VDec.SpqrProstEncodeVarintDecomp.spqrProstEncodeVarintIR evDeadBids
    (evCallees pl) _ 2 1 0
    hctx GeneratedLean.VDec.SpqrProstEncodeVarintDecomp.spqrProstEncodeVarint_decompiled
    GeneratedLean.VDec.SpqrProstEncodeVarintDecomp.spqrProstEncodeVarint_all64
    rfl rfl rfl rfl {} hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  apply VDec.Lift.irFnOkWith_abi2
  intro ab x0 x1 _
  let tpost := VDec.Lift.abiCallPost (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) [.i64 val, .i64 vecPtr] 1
  let post : List VDec.IR.Val → SepProp := fun rv => tpost rv ∗ VDec.IR.allocasUninit ab evIR.allocas 0
  change VDec.IR.IRReaches evIR (evCallees pl) ab post 0 [.i64 x0, .i64 x1] _ post
  refine VDec.IR.IRReaches.conseq (P' := ⌜x0 = val ∧ x1 = vecPtr ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗
    ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then AtomSep.emp else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)))
    (by dsimp only [prostEncodeVarintCapSpec, SpqrByteVecCapOwn, VDec.IR.allocasUninit, evIR,
          GeneratedLean.VDec.SpqrProstEncodeVarintDecomp.spqrProstEncodeVarintIR, VDec.IR.IRFn.markDeadBlocks]
        sep_perm) ?_
  ir_pure_left ⟨hx0, hx1, hfit⟩; subst x0 x1
  ir_pure_left ⟨hvec24, hle, hcap63, hbufNe, hbufBd⟩
  have hvpos : 1 ≤ (encodeVarint val).length := encodeVarint_len_pos val
  have hcapNe : cap ≠ 0 := by omega
  ir_sep_rw [show (if cap = 0 then AtomSep.emp else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) =
    (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) by simp [hcapNe]]
  have hB20 : ∀ (cur : List (BitVec 8)) (lastVal : BitVec 64),
      cur.length < cap → cur ++ [lastVal.truncate 8] = bs ++ encodeVarint val →
      VDec.IR.IRReaches evIR (evCallees pl) ab post 20
        [.i64 (BitVec.ofNat 64 cap), .i64 (BitVec.ofNat 64 cur.length), .i64 lastVal, .i64 vecPtr]
        (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 cur.length) ∗
          ptsTo bufPtr .full cur ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 cur.length) (cap - cur.length))
        (tailPost := post) := by
    intro cur lastVal hlt heq
    ir_enter; ir_branch hbr_eq
    · exfalso; simp only [beq_iff_eq] at hbr_eq
      have := congrArg BitVec.toNat hbr_eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64), Nat.mod_eq_of_lt (by omega : cur.length < 2 ^ 64)] at this; omega
    ir_sep_rw [ev_uninit_split1 bufPtr cur.length cap hlt hcap63]
    ir_enter; ir_steps
    have hmerge := store_byte_merge bufPtr cur (lastVal.truncate 8) (by omega)
    have hadd1 := bv64_ofNat_add_one (n := cur.length) (by omega)
    dsimp only [post, tpost, VDec.Lift.abiCallPost, prostEncodeVarintCapSpec, SpqrByteVecCapOwn,
      VDec.IR.allocasUninit, evIR, GeneratedLean.VDec.SpqrProstEncodeVarintDecomp.spqrProstEncodeVarintIR,
      VDec.IR.IRFn.markDeadBlocks]
    simp only [hcapNe, ↓reduceIte, AtomSep.sepConj_emp, ← heq, List.length_append, List.length_singleton, hadd1]
    refine AtomSep.pure_sepConj_intro_left ⟨hvec24, by omega, hcap63, hbufNe, hbufBd⟩ ?_
    sep_rw [AtomSep.Entails.of_eq hmerge]; sep_perm
  -- Helper: emit one continuation byte `b` from `cur`, updating `len` and `buf`.
  have hstep_byte : ∀ (cur : List (BitVec 8)) (b : BitVec 8), cur.length < cap →
      (ptsTo bufPtr .full cur ∗ ptsTo (bufPtr + BitVec.ofNat 64 cur.length) .full [b]) =
        ptsTo bufPtr .full (cur ++ [b]) :=
    fun cur b hlt => store_byte_merge bufPtr cur b (by omega)
  let mkB (k : Nat) : BitVec 8 := (val >>> k).truncate 8 ||| 0x80#8
  -- B0: load len, cap; check val < 0x80
  ir_enter; ir_steps; ir_branch hbr0
  · exact VDec.IR.IRReaches.conseq (by sep_perm)
      (hB20 bs val (by omega) (by rw [encodeVarint_1 (BitVec.lt_def.mpr (by ir_bv at hbr0; simpa using hbr0))]))
  have hev0 : encodeVarint val = mkB 0 :: encodeVarintAux 9 (val >>> 7) :=
    encodeVarint_step (by rw [BitVec.lt_def]; ir_bv at hbr0; simpa using hbr0)
  have hrem0 := rem_pos 9 (val >>> 7)
  -- Stage 1 (B1 -> B2): emit byte 0, check val ≥ 0x4000
  ev_emit(bs, mkB 0, by rw [hev0] at hfit; simp at hfit; omega, hbr1); swap
  · ir_enter
    refine VDec.IR.IRReaches.conseq (by sep_perm) (hB20 (bs ++ [mkB 0]) (val >>> 7) (by rw [hev0] at hfit; simp at hfit ⊢; omega) ?_)
    rw [List.append_assoc, hev0, encodeVarint_term ((shr7_lt_80_iff val).mpr (BitVec.lt_def.mpr (by ir_bv at hbr1; simpa using hbr1)))]; rfl
  have hev1 : encodeVarintAux 9 (val >>> 7) = mkB 7 :: encodeVarintAux 8 (val >>> 14) := by
    rw [encodeVarint_step ((hs_4000_iff val).mp (by rw [BitVec.lt_def]; ir_bv at hbr1; simpa using hbr1)), bv_shr_shr]
  have hrem1 := rem_pos 8 (val >>> 14)
  -- Stage 2 (B5 -> B6): emit byte 1, check val ≥ 0x200000
  let c1 := bs ++ [mkB 0]
  ev_emit(c1, mkB 7, by rw [hev0, hev1] at hfit; simp [c1] at hfit ⊢; omega, hbr2); swap
  · ir_enter
    refine VDec.IR.IRReaches.conseq (by sep_perm) (hB20 (c1 ++ [mkB 7]) (val >>> 14) (by rw [hev0, hev1] at hfit; simp [c1] at hfit ⊢; omega) ?_)
    simp only [c1, List.append_assoc, List.singleton_append, hev0, hev1,
      encodeVarint_term ((shr14_lt_80_iff val).mpr (BitVec.lt_def.mpr (by ir_bv at hbr2; simpa using hbr2)))]; rfl
  have hev2 : encodeVarintAux 8 (val >>> 14) = mkB 14 :: encodeVarintAux 7 (val >>> 21) := by
    rw [encodeVarint_step ((hs_200000_iff val).mp (by rw [BitVec.lt_def]; ir_bv at hbr2; simpa using hbr2)), bv_shr_shr]
  have hrem2 := rem_pos 7 (val >>> 21)
  -- Stage 3 (B9 -> B10): emit byte 2, check val >>> 28 ≠ 0
  let c2 := c1 ++ [mkB 7]
  ev_emit(c2, mkB 14, by rw [hev0, hev1, hev2] at hfit; simp [c2, c1] at hfit ⊢; omega, hbr3); swap
  · ir_enter
    refine VDec.IR.IRReaches.conseq (by sep_perm) (hB20 (c2 ++ [mkB 14]) (val >>> 21) (by rw [hev0, hev1, hev2] at hfit; simp [c2, c1] at hfit ⊢; omega) ?_)
    simp only [c2, c1, List.append_assoc, List.singleton_append, hev0, hev1, hev2,
      encodeVarint_term ((shr_lt_80_iff_next_zero val 21 (by decide)).mpr (by simpa using hbr3))]; rfl
  have hev3 : encodeVarintAux 7 (val >>> 21) = mkB 21 :: encodeVarintAux 6 (val >>> 28) := by
    rw [encodeVarint_step (by rw [shr_lt_80_iff_next_zero val 21 (by decide)]; simpa using hbr3), bv_shr_shr]
  have hrem3 := rem_pos 6 (val >>> 28)
  -- Stage 4 (B13 -> B14): emit byte 3, check val >>> 35 ≠ 0
  let c3 := c2 ++ [mkB 14]
  ev_emit(c3, mkB 21, by rw [hev0, hev1, hev2, hev3] at hfit; simp [c3, c2, c1] at hfit ⊢; omega, hbr4); swap
  · ir_enter
    refine VDec.IR.IRReaches.conseq (by sep_perm) (hB20 (c3 ++ [mkB 21]) (val >>> 28) (by rw [hev0, hev1, hev2, hev3] at hfit; simp [c3, c2, c1] at hfit ⊢; omega) ?_)
    simp only [c3, c2, c1, List.append_assoc, List.singleton_append, hev0, hev1, hev2, hev3,
      encodeVarint_term ((shr_lt_80_iff_next_zero val 28 (by decide)).mpr (by simpa using hbr4))]; rfl
  have hev4 : encodeVarintAux 6 (val >>> 28) = mkB 28 :: encodeVarintAux 5 (val >>> 35) := by
    rw [encodeVarint_step (by rw [shr_lt_80_iff_next_zero val 28 (by decide)]; simpa using hbr4), bv_shr_shr]
  have hrem4 := rem_pos 5 (val >>> 35)
  -- Stage 5 (B17 -> B18): emit byte 4, check val >>> 42 ≠ 0
  let c4 := c3 ++ [mkB 21]
  ev_emit(c4, mkB 28, by rw [hev0, hev1, hev2, hev3, hev4] at hfit; simp [c4, c3, c2, c1] at hfit ⊢; omega, hbr5); swap
  · ir_enter
    refine VDec.IR.IRReaches.conseq (by sep_perm) (hB20 (c4 ++ [mkB 28]) (val >>> 35) (by rw [hev0, hev1, hev2, hev3, hev4] at hfit; simp [c4, c3, c2, c1] at hfit ⊢; omega) ?_)
    simp only [c4, c3, c2, c1, List.append_assoc, List.singleton_append, hev0, hev1, hev2, hev3, hev4,
      encodeVarint_term ((shr_lt_80_iff_next_zero val 35 (by decide)).mpr (by simpa using hbr5))]; rfl
  have hev5 : encodeVarintAux 5 (val >>> 35) = mkB 35 :: encodeVarintAux 4 (val >>> 42) := by
    rw [encodeVarint_step (by rw [shr_lt_80_iff_next_zero val 35 (by decide)]; simpa using hbr5), bv_shr_shr]
  have hrem5 := rem_pos 4 (val >>> 42)
  -- Stage 6 (B24 -> B25): emit byte 5, check val >>> 49 == 0
  let c5 := c4 ++ [mkB 28]
  ev_emit(c5, mkB 35, by rw [hev0, hev1, hev2, hev3, hev4, hev5] at hfit; simp [c5, c4, c3, c2, c1] at hfit ⊢; omega, hbr6)
  · ir_enter
    refine VDec.IR.IRReaches.conseq (by sep_perm) (hB20 (c5 ++ [mkB 35]) (val >>> 42) (by rw [hev0, hev1, hev2, hev3, hev4, hev5] at hfit; simp [c5, c4, c3, c2, c1] at hfit ⊢; omega) ?_)
    simp only [c5, c4, c3, c2, c1, List.append_assoc, List.singleton_append, hev0, hev1, hev2, hev3, hev4, hev5,
      encodeVarint_term ((shr_lt_80_iff_next_zero val 42 (by decide)).mpr (by simpa using hbr6))]; rfl
  have hev6 : encodeVarintAux 4 (val >>> 42) = mkB 42 :: encodeVarintAux 3 (val >>> 49) := by
    rw [encodeVarint_step (by rw [shr_lt_80_iff_next_zero val 42 (by decide)]; simpa using hbr6), bv_shr_shr]
  have hrem6 := rem_pos 3 (val >>> 49)
  -- Stage 7 (B26 -> B27): emit byte 6, check val >>> 56 == 0
  let c6 := c5 ++ [mkB 35]
  ev_emit(c6, mkB 42, by rw [hev0, hev1, hev2, hev3, hev4, hev5, hev6] at hfit; simp [c6, c5, c4, c3, c2, c1] at hfit ⊢; omega, hbr7)
  · ir_enter
    refine VDec.IR.IRReaches.conseq (by sep_perm) (hB20 (c6 ++ [mkB 42]) (val >>> 49) (by rw [hev0, hev1, hev2, hev3, hev4, hev5, hev6] at hfit; simp [c6, c5, c4, c3, c2, c1] at hfit ⊢; omega) ?_)
    simp only [c6, c5, c4, c3, c2, c1, List.append_assoc, List.singleton_append, hev0, hev1, hev2, hev3, hev4, hev5, hev6,
      encodeVarint_term ((shr_lt_80_iff_next_zero val 49 (by decide)).mpr (by simpa using hbr7))]; rfl
  have hev7 : encodeVarintAux 3 (val >>> 49) = mkB 49 :: encodeVarintAux 2 (val >>> 56) := by
    rw [encodeVarint_step (by rw [shr_lt_80_iff_next_zero val 49 (by decide)]; simpa using hbr7), bv_shr_shr]
  have hrem7 := rem_pos 2 (val >>> 56)
  -- Stage 8 (B28 -> B29): emit byte 7, check bit 63 of val
  let c7 := c6 ++ [mkB 42]
  ev_emit(c7, mkB 49, by rw [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7] at hfit; simp [c7, c6, c5, c4, c3, c2, c1] at hfit ⊢; omega, hbr8); swap
  · ir_enter
    refine VDec.IR.IRReaches.conseq (by sep_perm) (hB20 (c7 ++ [mkB 49]) (val >>> 56) (by rw [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7] at hfit; simp [c7, c6, c5, c4, c3, c2, c1] at hfit ⊢; omega) ?_)
    simp only [c7, c6, c5, c4, c3, c2, c1, List.append_assoc, List.singleton_append, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7,
      encodeVarint_term ((shr56_lt_80_iff_msb_false val).mpr (by simpa using hbr8))]; rfl
  have hmsb1 : val.getLsbD 63 = true := by simpa using hbr8
  have hev8 : encodeVarintAux 2 (val >>> 56) = (val >>> 56).truncate 8 :: [1#8] := by
    rw [encodeVarint_step (by rw [shr56_lt_80_iff_msb_false]; simp [hmsb1]), bv_shr_shr,
      shr63_of_msb_true val hmsb1, ← byte9_msb_true_eq val hmsb1, encodeVarint_term (by decide)]; rfl
  -- Stage 9 (B36 -> B37 -> B20): emit byte 8, then final byte 1#8 via hB20
  let c8 := c7 ++ [mkB 49]; let b8 := (val >>> 56).truncate 8
  have hlt8 : c8.length < cap := by rw [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8] at hfit; simp [c8, c7, c6, c5, c4, c3, c2, c1] at hfit ⊢; omega
  ir_enter; ir_branch hcap8
  · exfalso; simp only [beq_iff_eq] at hcap8
    have := congrArg BitVec.toNat hcap8
    change cap % 2 ^ 64 = c8.length % 2 ^ 64 at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  ir_sep_rw [ev_uninit_split1 bufPtr c8.length cap hlt8 hcap63]; ir_enter; ir_steps
  have hadd8 : BitVec.ofNat 64 c8.length + 1#64 = BitVec.ofNat 64 (c8 ++ [b8]).length := by
    rw [bv64_ofNat_add_one (by omega)]; simp
  rw [hadd8, show c8.length + 1 = (c8 ++ [b8]).length by simp]
  ir_sep_rw [hstep_byte c8 b8 hlt8]
  refine VDec.IR.IRReaches.conseq (by sep_perm) (hB20 (c8 ++ [b8]) (BitVec.zeroExtend 64 1#32)
    (by rw [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8] at hfit; simp [c8, c7, c6, c5, c4, c3, c2, c1] at hfit ⊢; omega) ?_)
  simp only [c8, c7, c6, c5, c4, c3, c2, c1, b8, List.append_assoc, List.singleton_append, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8]; rfl

end LibsignalBinary.Proofs.Spqr.ProtoVarint
