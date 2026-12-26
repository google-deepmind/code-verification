/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5ProstEncodeVarintDecomp

/-!
# SPQR v1.6.0 `encode_varint` Pre-Reserved (`LibsignalBinary.Proofs.Spqr.ProtoVarint`)

Exports pure LEB128 helpers and proves the `0-sorry` pre-reserved `AbiCallOk` contract
`prost_encode_varint_cap_atom_ok` (`prostEncodeVarintCapSpec`) via ProofLib V5 Tier-1
(`BufReaches` + `v5_cfg_cases` over `SpqrV5ProstEncodeVarintDecomp`) with zero callee or
veneer hypotheses.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoVarint

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit Reaches StackBelow regsOwn
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeVarintAux)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  encodeVarintAtom SpqrByteVecCapOwn prostEncodeVarintCapSpec
  ptsTo_append_at uninit_split_at
)
open ProofLib.V4 (AllocaId BlockId V4CallSpec V4Fn Val)
open ProofLib.Arm64.V4 (
  Arm64AbiLowerSoundTermNoTpidr Arm64AtomHints Arm64EnvCtx AtomLiveVeneersLoaded
  arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers atomLiveVeneersLoaded_of_relocs
  checkArm64Atom fnUsesTlsBase isLiveAtomOffset readCallConvArgs
)
open ProofLib.Core.V5 (
  BufCell BufMem BufReaches Mem2RegPlan RegEnv
  checkMem2Reg_empty initRegs promoteFn
)
open ProofLib.Arm64.V5 (
  abiCallOk_of_funcIR_buf_noTpidr_conseq bufWitness_intro
)
open GeneratedLean.VDec.SpqrV5ProstEncodeVarintDecomp (
  spqrProstEncodeVarint_cc spqrProstEncodeVarint_ccTable
  spqrProstEncodeVarint_hints spqrProstEncodeVarint_l1
)

/-! ## 1. Pure LEB128 BitVector & `Proto.encodeVarint` Unfolding Lemmas -/

theorem bv_shr_shr (v : BitVec 64) (a b : Nat) :
    (v >>> a) >>> b = v >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_ushiftRight, Nat.add_assoc]

theorem shr7_lt_80_iff (v : BitVec 64) : (v >>> 7) < 0x80#64 ↔ v < 0x4000#64 := by
  rw [BitVec.lt_def, BitVec.lt_def, BitVec.toNat_ushiftRight]
  simp only [BitVec.toNat_ofNat]; omega

theorem shr14_lt_80_iff (v : BitVec 64) : (v >>> 14) < 0x80#64 ↔ v < 0x200000#64 := by
  rw [BitVec.lt_def, BitVec.lt_def, BitVec.toNat_ushiftRight]
  simp only [BitVec.toNat_ofNat]; omega

theorem shr_lt_80_iff_next_zero (v : BitVec 64) (k : Nat) (hk : k + 7 ≤ 63) :
    (v >>> k) < 0x80#64 ↔ (v >>> (k + 7)) = 0#64 := by
  have _ := hk
  rw [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.pow_add, ← Nat.div_div_eq_div_mul]
    exact Nat.div_eq_of_lt (by simpa using h)
  · intro h
    have h0 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.pow_add, ← Nat.div_div_eq_div_mul] at h0
    have hdiv : (v.toNat / 2 ^ k) / 128 = 0 := by simpa using h0
    simp only [BitVec.toNat_ofNat]; omega

theorem shr56_lt_80_iff_msb_false (v : BitVec 64) :
    (v >>> 56) < 0x80#64 ↔ v.getLsbD 63 = false := by
  rw [BitVec.lt_def, BitVec.toNat_ushiftRight, BitVec.getLsbD]
  simp only [BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
  have := v.isLt; omega

theorem cont_w0_eq (v : BitVec 64) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 v) ||| 18446743528248704896#64))) =
      (v.truncate 8 ||| 0x80#8) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    hi, decide_true, Bool.true_and, show i < 32 by omega, show i < 64 by omega]
  have hm : (18446743528248704896#64 : BitVec 64).getLsbD i = (0x80#8 : BitVec 8).getLsbD i := by
    interval_cases i <;> decide
  rw [hm]

private theorem ev_lsr32_trunc8 (v : BitVec 64) (k : Nat) (hk : k + 8 ≤ 32) :
    (BitVec.truncate 32 v >>> k).truncate 8 = (v >>> k).truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    hi, decide_true, Bool.true_and, show k + i < 32 by omega]

theorem cont_w32_shr_eq (v : BitVec 64) (k : Nat) (hk : k + 8 ≤ 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 v) >>> k))
      else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
        BitVec.zeroExtend 64 ((BitVec.truncate 32 v).sshiftRight k)
      else BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 v) >>> k &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 (32 - k) - 1))))) ||| 18446743528248704896#64))) =
      ((v >>> k).truncate 8 ||| 0x80#8) := by
  have hif : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  simp only [hif, ↓reduceIte]
  rw [cont_w0_eq]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    hi, decide_true, Bool.true_and, show i < 32 by omega, show i < 64 by omega,
    show k + i < 32 by omega, show k + i < 64 by omega]

theorem lsr64_ubfm_eq (v : BitVec 64) (k : Nat) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then v >>> k
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then v.sshiftRight k
     else v >>> k &&& BitVec.ofNat 64 (Nat.shiftLeft 1 (64 - k) - 1)) = v >>> k := rfl

theorem cont_x64_shr_eq (v : BitVec 64) (k : Nat) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (v >>> k)) ||| 18446743528248704896#64))) =
      ((v >>> k).truncate 8 ||| 0x80#8) :=
  cont_w0_eq (v >>> k)

theorem byte9_msb_true_eq (v : BitVec 64) (hmsb : v.getLsbD 63 = true) :
    (v >>> 56).truncate 8 = ((v >>> 56).truncate 8 ||| 0x80#8) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  rcases (by omega : i < 7 ∨ i = 7) with h7 | rfl
  · have h0 : (0x80#8 : BitVec 8).getLsbD i = false := by interval_cases i <;> decide
    simp [h0]
  · simp [hmsb]

theorem shr63_of_msb_true (v : BitVec 64) (hmsb : v.getLsbD 63 = true) :
    v >>> 63 = 1#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hmsb
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  have := v.isLt; omega

theorem rem_pos (f : Nat) (x : BitVec 64) : 1 ≤ (encodeVarintAux f x).length := by
  cases f <;> simp only [encodeVarintAux]
  · simp
  · split <;> simp

theorem encodeVarint_len_pos (v : BitVec 64) : 1 ≤ (encodeVarint v).length :=
  rem_pos 10 v

private theorem encodeVarintAux_len_le : ∀ (f : Nat) (v : BitVec 64),
    v.toNat < 2 ^ (7 * (f + 1)) → (encodeVarintAux (f + 1) v).length ≤ f + 1
  | 0, v, hv => by
    have hlt : v < 0x80#64 := by
      rw [BitVec.lt_def]; simp only [BitVec.toNat_ofNat]; simpa using hv
    simp [encodeVarintAux, hlt]
  | f + 1, v, hv => by
    rw [encodeVarintAux]
    split
    · simp
    · simp only [List.length_cons]
      have hsub : (v >>> 7).toNat < 2 ^ (7 * (f + 1)) := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (7 * (f + 2)) = 2 ^ (7 * (f + 1)) * 2 ^ 7 := by
          rw [show 7 * (f + 2) = 7 * (f + 1) + 7 by omega, Nat.pow_add]
        rw [hpow] at hv
        exact Nat.div_lt_of_lt_mul (by omega)
      have ih := encodeVarintAux_len_le f (v >>> 7) hsub
      omega

theorem encodeVarint_len_le_10 (v : BitVec 64) : (encodeVarint v).length ≤ 10 :=
  encodeVarintAux_len_le 9 v (Nat.lt_trans v.isLt (by decide))

theorem encodeVarint_1 {v : BitVec 64} (h : v < 0x80#64) :
    encodeVarint v = [v.truncate 8] := by
  simp [encodeVarint, encodeVarintAux, h]

theorem encodeVarint_step {f : Nat} {v : BitVec 64} (h : ¬ v < 0x80#64) :
    encodeVarintAux (f + 1) v = (v.truncate 8 ||| 0x80#8) :: encodeVarintAux f (v >>> 7) := by
  simp [encodeVarintAux, h]

theorem encodeVarint_term {f : Nat} {v : BitVec 64} (h : v < 0x80#64) :
    encodeVarintAux (f + 1) v = [v.truncate 8] := by
  simp [encodeVarintAux, h]

theorem hs_4000_iff (v : BitVec 64) : ¬ v < 0x4000#64 ↔ ¬ (v >>> 7) < 0x80#64 :=
  not_congr (shr7_lt_80_iff v).symm

theorem hs_200000_iff (v : BitVec 64) : ¬ v < 0x200000#64 ↔ ¬ (v >>> 14) < 0x80#64 :=
  not_congr (shr14_lt_80_iff v).symm

/-! ## 2. Framing Helpers & Saved-Register Definitions -/

theorem bv64_cap_ne_len {cap n : Nat} (hlt : n < cap) (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == BitVec.ofNat 64 n) = true → False := by
  intro h
  have hnat := congrArg BitVec.toNat (beq_iff_eq.mp h)
  simp only [BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

theorem bv64_ofNat_add_one {n : Nat} (hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn]

theorem store_byte_merge (bufPtr : BitVec 64) (cur : List (BitVec 8)) (b : BitVec 8)
    (hbd : bufPtr.toNat + (cur.length + 1) ≤ 2 ^ 64) :
    (ptsTo bufPtr .full cur ∗ ptsTo (bufPtr + BitVec.ofNat 64 cur.length) .full [b]) =
      ptsTo bufPtr .full (cur ++ [b]) :=
  ptsTo_append_at bufPtr cur [b] hbd

/-- Permute the spatial frame after `ctx ∗ regsOwn r`, unifying `r` directly with the goal's
    concrete `MachineRegs` record before elaborating subgoals. -/
theorem reaches_perm_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ Q_rest) post)
    (hperm : rest ⊢ Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ hperm)) h

theorem swap_past_ctx_regs (P ctx : SepProp) (r : MachineRegs) (rest : SepProp) :
    (P ∗ ctx ∗ regsOwn r ∗ rest) = (ctx ∗ regsOwn r ∗ P ∗ rest) :=
  AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)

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
  ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl,
    x21_eq := hnext.x21_eq.trans hs.2.x21_eq, x22_eq := hnext.x22_eq.trans hs.2.x22_eq,
    x23_eq := hnext.x23_eq.trans hs.2.x23_eq, x24_eq := hnext.x24_eq.trans hs.2.x24_eq,
    x25_eq := hnext.x25_eq.trans hs.2.x25_eq, x26_eq := hnext.x26_eq.trans hs.2.x26_eq,
    x27_eq := hnext.x27_eq.trans hs.2.x27_eq, x28_eq := hnext.x28_eq.trans hs.2.x28_eq,
    x29_eq := rfl, sp_eq := hsp,
    d8_eq := hnext.d8_eq.trans hs.2.d8_eq, d9_eq := hnext.d9_eq.trans hs.2.d9_eq,
    d10_eq := hnext.d10_eq.trans hs.2.d10_eq, d11_eq := hnext.d11_eq.trans hs.2.d11_eq,
    d12_eq := hnext.d12_eq.trans hs.2.d12_eq, d13_eq := hnext.d13_eq.trans hs.2.d13_eq,
    d14_eq := hnext.d14_eq.trans hs.2.d14_eq, d15_eq := hnext.d15_eq.trans hs.2.d15_eq }⟩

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

/-! ## 3. ProofLib V5 Tier-1 Dead-Block Lowering & Pre-Reserved `encode_varint` Proof -/

private def evDeadBids : List Nat := [4, 8, 12, 16, 22, 23, 31, 32, 33, 34, 35, 38]

private def evHintsDead : Arm64AtomHints :=
  { spqrProstEncodeVarint_hints with
    blocks := spqrProstEncodeVarint_hints.blocks.mapIdx fun i h =>
      if i ∈ evDeadBids then { h with dead := true } else h }

private def evFnDead : V4Fn :=
  { spqrProstEncodeVarint_l1 with
    blocks := spqrProstEncodeVarint_l1.blocks.mapIdx fun i b =>
      if i ∈ evDeadBids then { b with ops := [], term := .unreachable } else b }

private theorem ev_atom_dead_ok :
    checkArm64Atom encodeVarintAtom spqrProstEncodeVarint_ccTable evHintsDead evFnDead = true := by
  decide +kernel

private theorem ev_no_tls : fnUsesTlsBase evFnDead = false := by
  decide

private theorem ev_no_live_call_reloc :
    ∀ r ∈ encodeVarintAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      ¬ isLiveAtomOffset evHintsDead r.offset := by
  have hchk : encodeVarintAtom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !(evHintsDead.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
    decide
  intro r hmem hkind hlive
  have hr := List.all_eq_true.mp hchk r hmem
  rcases hlive with ⟨b, hbmem, hbdead, hlo, hhi⟩
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  have hany : evHintsDead.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hbmem, by simp [hbdead, hlo, hhi]⟩
  simp [hk, hany] at hr

private theorem ev_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded encodeVarintAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr encodeVarintAtom.id) ctx
      (Arm64EnvCtx.empty (fun _ => 0#64) spqrProstEncodeVarint_ccTable)
      spqrProstEncodeVarint_cc 48 .sysv evFnDead := by
  refine arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit encodeVarintAtom pl ctx
    spqrProstEncodeVarint_ccTable spqrProstEncodeVarint_cc evHintsDead evFnDead
    (Arm64EnvCtx.empty (fun _ => 0#64) spqrProstEncodeVarint_ccTable)
    rfl (fun _ h => h) ev_no_tls hctx ?_ ev_atom_dead_ok (fun _ _ _ _ _ _ _ h => False.elim h)
  exact Entails.trans (by sep_cancel : ctx ⊢ AtomSep.emp)
    (atomLiveVeneersLoaded_of_relocs fun r hmem hkind hlive =>
      False.elim (ev_no_live_call_reloc r hmem hkind hlive))

private theorem abiCallOk_pre_materialize_uninit {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {addr : BitVec 64} {len : Nat}
    {P : MachineRegs → SepProp}
    (hPre : ∀ rb, spec.pre rb ⊢ ptsToUninit addr len ∗ P rb)
    (hBody : ∀ initBs : List (BitVec 8), initBs.length = len →
      AbiCallOk onExit entry ctx { spec with pre := fun rb => ptsTo addr .full initBs ∗ P rb }) :
    AbiCallOk onExit entry ctx spec := by
  intro rb cap hsp hcap
  refine Reaches.mono_pre (by sep_rw [hPre rb]; sep_perm) ?_
  refine Reaches.materialize_uninit addr len fun initBs hlen => ?_
  exact Reaches.mono_pre (by dsimp only; sep_perm) (hBody initBs hlen rb cap hsp hcap)

private def mkB (val : BitVec 64) (k : Nat) : BitVec 8 :=
  (val >>> k).truncate 8 ||| 0x80#8

private def evPrefix (val : BitVec 64) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => evPrefix val n ++ [mkB val (7 * n)]

private theorem evPrefix_length (val : BitVec 64) : ∀ n, (evPrefix val n).length = n
  | 0 => rfl
  | n + 1 => by simp [evPrefix, evPrefix_length val n]

private def evRetVal (val : BitVec 64) : BitVec 64 :=
  BitVec.zeroExtend 64 ((encodeVarint val).getLast
    (List.ne_nil_of_length_pos (by have := encodeVarint_len_pos val; omega)))

private theorem evRetVal_eq_of_lt {val lastVal : BitVec 64} {bs pref : List (BitVec 8)}
    (hlt : lastVal < 0x80#64) (heq : pref ++ [lastVal.truncate 8] = bs ++ encodeVarint val) :
    lastVal = evRetVal val := by
  have hne : encodeVarint val ≠ [] :=
    List.ne_nil_of_length_pos (by have := encodeVarint_len_pos val; omega)
  have hlast : lastVal.truncate 8 = (encodeVarint val).getLast hne := by
    have h1 := congrArg (·.getLast?) heq
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_append_of_ne_nil _ hne,
        List.getLast?_singleton, List.getLast?_eq_some_getLast hne] at h1
    exact Option.some.inj h1
  dsimp only [evRetVal]; rw [← hlast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.lt_def] at hlt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hlt ⊢
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem list_set_take_succ : ∀ (xs : List (BitVec 8)) (k : Nat) (b : BitVec 8),
    k < xs.length → (xs.set k b).take (k + 1) = xs.take k ++ [b]
  | [], _, _, hk => by simp at hk
  | _ :: _, 0, _, _ => by simp
  | x :: xs, k + 1, b, hk => by
    simp [list_set_take_succ xs k b (by simp at hk; omega)]

private theorem ev_trunc_or80_32 (x : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (x ||| 0xffffff80#32)) =
      x.truncate 8 ||| 0x80#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    hi, decide_true, Bool.true_and, show i < 64 by omega]
  have hm : (0xffffff80#32 : BitVec 32).getLsbD i = (0x80#8 : BitVec 8).getLsbD i := by
    interval_cases i <;> decide
  rw [hm]

private theorem ev_trunc_or80_64 (x : BitVec 64) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 x ||| 0xffffff80#32)) =
      x.truncate 8 ||| 0x80#8 := by
  rw [ev_trunc_or80_32]; simp [BitVec.truncate_eq_setWidth]

private theorem ev_trunc_or80_lsr32 (v : BitVec 64) (k : Nat) (hk : k + 8 ≤ 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 ((BitVec.truncate 32 v >>> k) ||| 0xffffff80#32)) =
      mkB v k := by
  rw [ev_trunc_or80_32, ev_lsr32_trunc8 v k hk]; rfl

private theorem bv64_and_msb_eq_zero_iff (v : BitVec 64) :
    (v &&& 9223372036854775808#64 == 0#64) = true ↔ v.getLsbD 63 = false := by
  rw [beq_iff_eq, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
  constructor
  · intro h
    have hb := congrArg (fun x : BitVec 64 => x.getLsbD 63) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
    have h63 : v.getLsbD 63 = false := by simpa using hb
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h63
    exact h63
  · intro h
    apply BitVec.eq_of_toNat_eq
    have hlt : v.toNat < 2 ^ 63 := by have := v.isLt; omega
    have hlo : v.toNat &&& 2 ^ 63 = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : 63 = i
      · subst hi; simp [Nat.testBit_eq_decide_div_mod_eq, h]
      · simp [hi]
    simpa [BitVec.toNat_and] using hlo

private theorem ule_iff_not_lt {a b : BitVec 64} : a.ule b = true ↔ ¬ b < a := by
  rw [BitVec.ule_iff_le, BitVec.le_def, BitVec.lt_def]; omega

private theorem not_ule_iff_lt {a b : BitVec 64} : (!a.ule b) = true ↔ b < a := by
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ule_iff_not_lt, Classical.not_not]

private theorem bufCell_read_u64 (base v : BitVec 64) :
    (BufCell.init base .full (leBytes64 v)).read base .w64 = some (.int .w64 v) := by
  rw [BufCell.read_init_zero base .full (leBytes64 v) .w64 (by simp) (by simp)]
  rw [List.take_of_length_le (by simp)]
  exact congrArg some (ProofLib.V4.Tactics.val_decodeLE_w64 v)

private theorem bufCell_write_u64 (base vOld vNew : BitVec 64) :
    (BufCell.init base .full (leBytes64 vOld)).write base .w64 (.int .w64 vNew) =
      some [.init base .full (leBytes64 vNew)] := by
  rw [BufCell.write_init_zero base (leBytes64 vOld) .w64 (.int .w64 vNew) (by simp) (by simp)]
  simp [ProofLib.V4.Val.encodeLE, ProofLib.Core.V5.updateBytes]

private theorem bv64_sub_eq_zero_false {cap n : Nat} (hlt : n < cap) (hcap : cap < 2 ^ 63)
    (h : (BitVec.ofNat 64 cap - BitVec.ofNat 64 n == 0#64) = true) : False := by
  have heq : BitVec.ofNat 64 cap = BitVec.ofNat 64 n := by
    have h0 := congrArg (· + BitVec.ofNat 64 n) (beq_iff_eq.mp h)
    simpa [BitVec.sub_add_cancel] using h0
  exact bv64_cap_ne_len hlt hcap (beq_iff_eq.mpr heq)

private def evCutBlocks : List BlockId := [0, 1, 5, 9, 13, 17, 24, 26, 28, 36, 20]

private abbrev evVecMem (vecPtr bufPtr : BitVec 64) (cap curLen : Nat)
    (curBuf : List (BitVec 8)) : BufMem :=
  [.init vecPtr .full (leBytes64 (BitVec.ofNat 64 cap)),
   .init (vecPtr + 8#64) .full (leBytes64 bufPtr),
   .init (vecPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 curLen)),
   .init bufPtr .full curBuf]

private abbrev evStageInv (val vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs curBuf : List (BitVec 8)) (k stage : Nat) (vs expectedVs : List Val) (m : BufMem) : Prop :=
  k = 9 - stage ∧ vs = expectedVs ∧
  curBuf.take (bs.length + stage) = bs ++ evPrefix val stage ∧
  encodeVarint val = evPrefix val (stage + 1) ++ encodeVarintAux (9 - stage) (val >>> (7 * (stage + 1))) ∧
  m = evVecMem vecPtr bufPtr cap (bs.length + stage) curBuf

private def evInv (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (b : BlockId) (vs : List Val) (_rs : RegEnv) (m : BufMem) (k : Nat) : Prop :=
  ∃ curBuf : List (BitVec 8),
    curBuf.length = bs.length + (encodeVarint val).length ∧
    match b with
    | 0 => k = 10 ∧ vs = [.int .w64 val, .int .w64 vecPtr] ∧
        curBuf.take bs.length = bs ∧ m = evVecMem vecPtr bufPtr cap bs.length curBuf
    | 1 => evStageInv val vecPtr bufPtr cap bs curBuf k 0 vs
        [.int .w64 val, .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (BitVec.ofNat 64 cap)] m
    | 5 => evStageInv val vecPtr bufPtr cap bs curBuf k 1 vs
        [.int .w64 val, .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 (bs.length + 1)), .int .w64 (BitVec.ofNat 64 cap), .int .w64 bufPtr] m
    | 9 => evStageInv val vecPtr bufPtr cap bs curBuf k 2 vs
        [.int .w64 val, .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 (bs.length + 2)), .int .w64 (BitVec.ofNat 64 cap), .int .w64 bufPtr] m
    | 13 => evStageInv val vecPtr bufPtr cap bs curBuf k 3 vs
        [.int .w64 val, .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 (bs.length + 3)), .int .w64 (BitVec.ofNat 64 cap), .int .w64 (val >>> 28)] m
    | 17 => evStageInv val vecPtr bufPtr cap bs curBuf k 4 vs
        [.int .w64 val, .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 (bs.length + 4)), .int .w64 (BitVec.ofNat 64 cap), .int .w64 bufPtr, .int .w64 (val >>> 35), .int .w64 (val >>> 28)] m
    | 24 => evStageInv val vecPtr bufPtr cap bs curBuf k 5 vs
        [.int .w64 val, .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 (bs.length + 5)), .int .w64 (BitVec.ofNat 64 cap), .int .w64 bufPtr, .int .w64 (val >>> 35), .int .w64 (val >>> 42)] m
    | 26 => evStageInv val vecPtr bufPtr cap bs curBuf k 6 vs
        [.int .w64 val, .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 (bs.length + 6)), .int .w64 (BitVec.ofNat 64 cap), .int .w64 (val >>> 49), .int .w64 (val >>> 42)] m
    | 28 => evStageInv val vecPtr bufPtr cap bs curBuf k 7 vs
        [.int .w64 val, .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 (bs.length + 7)), .int .w64 (BitVec.ofNat 64 cap), .int .w64 (val >>> 56), .int .w64 (val >>> 49), .int .w64 bufPtr] m
    | 36 => k = 1 ∧ vs = [.int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 (bs.length + 8)), .int .w64 (BitVec.ofNat 64 cap), .int .w64 (val >>> 56), .int .w64 bufPtr] ∧
        curBuf.take (bs.length + 8) = bs ++ evPrefix val 8 ∧
        encodeVarint val = evPrefix val 8 ++ [(val >>> 56).truncate 8, 1#8] ∧
        m = evVecMem vecPtr bufPtr cap (bs.length + 8) curBuf
    | 20 => k = 0 ∧ ∃ curLen lastVal,
        vs = [.int .w64 lastVal, .int .w64 vecPtr, .int .w64 (BitVec.ofNat 64 curLen), .int .w64 (BitVec.ofNat 64 cap)] ∧
        lastVal < 0x80#64 ∧ curLen + 1 = curBuf.length ∧
        curBuf.take curLen ++ [lastVal.truncate 8] = bs ++ encodeVarint val ∧
        m = evVecMem vecPtr bufPtr cap curLen curBuf
    | _ => False

set_option hygiene false in
local macro "ev_stage_step" : tactic =>
  `(tactic| (
    buf_enter; try buf_pure; buf_branch
    · rename_i hcap; exact False.elim (bv64_sub_eq_zero_false (by omega) hcap63 hcap)
    buf_enter; try buf_pure
    try (buf_load 1; · exact bufCell_read_u64 _ _)
    try buf_pure
    buf_store 3; · exact BufCell.write_init_w8 _ _ _ _ (by omega) hlt_buf
    try buf_pure
    try (buf_load 0; · exact bufCell_read_u64 _ _)
    try buf_pure
    buf_store 2; · exact bufCell_write_u64 _ _ _
    try buf_pure
    rw [bv64_ofNat_add_one (by omega)]
    try rw [ev_trunc_or80_lsr32 val _ (by decide)]
    try rw [ev_trunc_or80_64]))

set_option hygiene false in
local macro "ev_go_next" "(" nb:term "," nk:term "," idx:term "," sh:term "," hge:term ")" : tactic =>
  `(tactic| (
    have hev' : encodeVarintAux ($nk + 1) (val >>> $sh) =
        mkB val $sh :: encodeVarintAux $nk (val >>> ($sh + 7)) := by
      rw [encodeVarint_step $hge, bv_shr_shr]; rfl
    exact hJump $nb (by decide) _ _ _ $nk (by omega)
      ⟨curBuf.set $idx _, by simp [hlen], rfl, rfl,
       by rw [list_set_take_succ curBuf $idx _ hlt_buf, htake, List.append_assoc]; rfl,
       by rw [hev, hev']; change _ = (evPrefix val _ ++ [_]) ++ _; rw [List.append_assoc]; rfl, rfl⟩))

set_option hygiene false in
local macro "ev_go_done" "(" f:term "," idx:term "," sh:term "," hlt:term ")" : tactic =>
  `(tactic| (
    have hlt' : val >>> $sh < 0x80#64 := $hlt
    have hev' : encodeVarintAux $f (val >>> $sh) = [(val >>> $sh).truncate 8] := encodeVarint_term hlt'
    buf_enter; try buf_pure
    exact hJump 20 (by decide) _ _ _ 0 (by omega)
      ⟨curBuf.set $idx _, by simp [hlen], rfl, $idx + 1, val >>> $sh, rfl, hlt',
       by rw [List.length_set, hlen, hev, hev', List.length_append, evPrefix_length, List.length_singleton],
       by rw [list_set_take_succ curBuf $idx _ hlt_buf, htake, List.append_assoc, hev, hev', List.append_assoc]; rfl, rfl⟩))

private theorem ev_bufReaches (val vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs initBs : List (BitVec 8)) (ab : AllocaId → BitVec 64)
    (hfit : bs.length + (encodeVarint val).length ≤ cap) (hcap63 : cap < 2 ^ 63)
    (hinit : initBs.length = (encodeVarint val).length) :
    BufReaches (promoteFn evFnDead Mem2RegPlan.empty) (fun _ => 0#64) ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 (evRetVal val)] nrs) ∧
        m' = evVecMem vecPtr bufPtr cap (bs.length + (encodeVarint val).length) (bs ++ encodeVarint val))
      0 [.int .w64 val, .int .w64 vecPtr] (initRegs Mem2RegPlan.empty)
      (evVecMem vecPtr bufPtr cap bs.length (bs ++ initBs)) := by
  refine BufReaches.of_cfgTable_blocks evCutBlocks (evInv val vecPtr bufPtr cap bs) ?_
    0 (by decide) [.int .w64 val, .int .w64 vecPtr] (initRegs Mem2RegPlan.empty)
    (evVecMem vecPtr bufPtr cap bs.length (bs ++ initBs)) 10
    ⟨bs ++ initBs, by simp [hinit], rfl, rfl, by simp, rfl⟩
  v5_cfg_cases [0, 1, 5, 9, 13, 17, 24, 26, 28, 36, 20]
  case block_0 vs rs m k hJump hInv =>
    rcases hInv with ⟨curBuf, hlen, rfl, rfl, htake, rfl⟩
    buf_enter; buf_pure; buf_load 2; · exact bufCell_read_u64 _ _
    buf_load 0; · exact bufCell_read_u64 _ _
    buf_pure; buf_branch
    case isTrue hbr =>
      have hlt : val < 0x80#64 := not_ule_iff_lt.mp hbr
      exact hJump 20 (by decide) _ _ _ 0 (by omega)
        ⟨curBuf, hlen, rfl, bs.length, val, rfl, hlt, by rw [hlen, encodeVarint_1 hlt]; simp,
         by rw [htake, encodeVarint_1 hlt], rfl⟩
    case isFalse hbr =>
      have hge : ¬ val < 0x80#64 := ule_iff_not_lt.mp (by simpa using hbr)
      exact hJump 1 (by decide) _ _ _ 9 (by omega)
        ⟨curBuf, hlen, rfl, rfl, by simpa [evPrefix] using htake,
         by unfold encodeVarint; simpa [evPrefix, mkB] using encodeVarint_step (f := 9) hge, rfl⟩
  case block_1 vs rs m k hJump hInv =>
    rcases hInv with ⟨curBuf, hlen, rfl, rfl, htake, hev, rfl⟩
    rw [Nat.add_zero] at htake
    have hrem := rem_pos 9 (val >>> 7)
    have hlt_buf : bs.length < curBuf.length := by rw [hlen, hev, List.length_append, evPrefix_length]; omega
    ev_stage_step; buf_branch
    case isTrue hbr => ev_go_next(5, 8, bs.length, 7, (hs_4000_iff val).mp (ule_iff_not_lt.mp hbr))
    case isFalse hbr => ev_go_done(9, bs.length, 7, (shr7_lt_80_iff val).mpr (not_ule_iff_lt.mp (by simp [hbr])))
  case block_5 vs rs m k hJump hInv =>
    rcases hInv with ⟨curBuf, hlen, rfl, rfl, htake, hev, rfl⟩
    have hrem := rem_pos 8 (val >>> 14)
    have hlt_buf : bs.length + 1 < curBuf.length := by rw [hlen, hev, List.length_append, evPrefix_length]; omega
    ev_stage_step; buf_branch
    case isTrue hbr => ev_go_next(9, 7, bs.length + 1, 14, (hs_200000_iff val).mp (ule_iff_not_lt.mp hbr))
    case isFalse hbr => ev_go_done(8, bs.length + 1, 14, (shr14_lt_80_iff val).mpr (not_ule_iff_lt.mp (by simp [hbr])))
  case block_9 vs rs m k hJump hInv =>
    rcases hInv with ⟨curBuf, hlen, rfl, rfl, htake, hev, rfl⟩
    have hrem := rem_pos 7 (val >>> 21)
    have hlt_buf : bs.length + 2 < curBuf.length := by rw [hlen, hev, List.length_append, evPrefix_length]; omega
    ev_stage_step; buf_branch
    case isTrue hbr => ev_go_next(13, 6, bs.length + 2, 21, by rw [shr_lt_80_iff_next_zero val 21 (by decide)]; simpa using hbr)
    case isFalse hbr => ev_go_done(7, bs.length + 2, 21, (shr_lt_80_iff_next_zero val 21 (by decide)).mpr (by simpa using hbr))
  case block_13 vs rs m k hJump hInv =>
    rcases hInv with ⟨curBuf, hlen, rfl, rfl, htake, hev, rfl⟩
    have hrem := rem_pos 6 (val >>> 28)
    have hlt_buf : bs.length + 3 < curBuf.length := by rw [hlen, hev, List.length_append, evPrefix_length]; omega
    ev_stage_step; buf_branch
    case isTrue hbr => ev_go_next(17, 5, bs.length + 3, 28, by rw [shr_lt_80_iff_next_zero val 28 (by decide)]; simpa using hbr)
    case isFalse hbr => ev_go_done(6, bs.length + 3, 28, (shr_lt_80_iff_next_zero val 28 (by decide)).mpr (by simpa using hbr))
  case block_17 vs rs m k hJump hInv =>
    rcases hInv with ⟨curBuf, hlen, rfl, rfl, htake, hev, rfl⟩
    have hrem := rem_pos 5 (val >>> 35)
    have hlt_buf : bs.length + 4 < curBuf.length := by rw [hlen, hev, List.length_append, evPrefix_length]; omega
    ev_stage_step; buf_branch
    case isTrue hbr => ev_go_next(24, 4, bs.length + 4, 35, by rw [shr_lt_80_iff_next_zero val 35 (by decide)]; simpa using hbr)
    case isFalse hbr => ev_go_done(5, bs.length + 4, 35, (shr_lt_80_iff_next_zero val 35 (by decide)).mpr (by simpa using hbr))
  case block_24 vs rs m k hJump hInv =>
    rcases hInv with ⟨curBuf, hlen, rfl, rfl, htake, hev, rfl⟩
    have hrem := rem_pos 4 (val >>> 42)
    have hlt_buf : bs.length + 5 < curBuf.length := by rw [hlen, hev, List.length_append, evPrefix_length]; omega
    ev_stage_step; buf_branch
    case isTrue hbr => ev_go_done(4, bs.length + 5, 42, (shr_lt_80_iff_next_zero val 42 (by decide)).mpr (by simpa using hbr))
    case isFalse hbr => ev_go_next(26, 3, bs.length + 5, 42, by rw [shr_lt_80_iff_next_zero val 42 (by decide)]; simpa using hbr)
  case block_26 vs rs m k hJump hInv =>
    rcases hInv with ⟨curBuf, hlen, rfl, rfl, htake, hev, rfl⟩
    have hrem := rem_pos 3 (val >>> 49)
    have hlt_buf : bs.length + 6 < curBuf.length := by rw [hlen, hev, List.length_append, evPrefix_length]; omega
    ev_stage_step; buf_branch
    case isTrue hbr => ev_go_done(3, bs.length + 6, 49, (shr_lt_80_iff_next_zero val 49 (by decide)).mpr (by simpa using hbr))
    case isFalse hbr => ev_go_next(28, 2, bs.length + 6, 49, by rw [shr_lt_80_iff_next_zero val 49 (by decide)]; simpa using hbr)
  case block_28 vs rs m k hJump hInv =>
    rcases hInv with ⟨curBuf, hlen, rfl, rfl, htake, hev, rfl⟩
    have hrem := rem_pos 2 (val >>> 56)
    have hlt_buf : bs.length + 7 < curBuf.length := by rw [hlen, hev, List.length_append, evPrefix_length]; omega
    ev_stage_step; buf_branch
    case isTrue hbr =>
      have hmsb : val.getLsbD 63 = true := by
        have h0 : (val &&& 9223372036854775808#64 == 0#64) = false := by simpa using hbr
        cases hb : val.getLsbD 63
        · exfalso; have := (bv64_and_msb_eq_zero_iff val).mpr hb; rw [h0] at this; cases this
        · rfl
      have hev8 : encodeVarintAux 2 (val >>> 56) = (val >>> 56).truncate 8 :: [1#8] := by
        rw [encodeVarint_step (by rw [shr56_lt_80_iff_msb_false]; simp [hmsb]), bv_shr_shr,
          shr63_of_msb_true val hmsb, ← byte9_msb_true_eq val hmsb, encodeVarint_term (by decide)]; rfl
      exact hJump 36 (by decide) _ _ _ 1 (by omega)
        ⟨curBuf.set (bs.length + 7) (mkB val 49), by simp [hlen], rfl, rfl,
         by rw [list_set_take_succ curBuf (bs.length + 7) _ hlt_buf, htake, List.append_assoc]; rfl,
         by rw [hev, hev8], rfl⟩
    case isFalse hbr =>
      ev_go_done(2, bs.length + 7, 56, (shr56_lt_80_iff_msb_false val).mpr ((bv64_and_msb_eq_zero_iff val).mp (by simpa using hbr)))
  case block_36 vs rs m k hJump hInv =>
    rcases hInv with ⟨curBuf, hlen, rfl, rfl, htake, hev, rfl⟩
    have hlt_buf : bs.length + 8 < curBuf.length := by rw [hlen, hev, List.length_append, evPrefix_length]; simp
    ev_stage_step
    exact hJump 20 (by decide) _ _ _ 0 (by omega)
      ⟨curBuf.set (bs.length + 8) ((val >>> 56).truncate 8), by simp [hlen], rfl,
       bs.length + 9, BitVec.zeroExtend 64 1#32, rfl, by decide,
       by rw [List.length_set, hlen, hev, List.length_append, evPrefix_length]; simp,
       by rw [list_set_take_succ curBuf (bs.length + 8) _ hlt_buf, htake, List.append_assoc, hev, List.append_assoc]; rfl, rfl⟩
  case block_20 vs rs m k hJump hInv =>
    rcases hInv with ⟨curBuf, hlen, rfl, curLen, lastVal, rfl, hltLast, hcur, htake, rfl⟩
    buf_enter; buf_pure; buf_branch
    case isTrue hcap => exact False.elim (bv64_sub_eq_zero_false (by omega) hcap63 hcap)
    case isFalse _ =>
      buf_enter; buf_pure; buf_load 1; · exact bufCell_read_u64 _ _
      buf_pure; buf_store 3; · exact BufCell.write_init_w8 _ _ _ _ (by omega) (by omega)
      buf_pure; buf_store 2; · exact bufCell_write_u64 _ _ _
      buf_ret
      have hrv : lastVal = evRetVal val := evRetVal_eq_of_lt hltLast htake
      have hset : curBuf.set curLen (lastVal.truncate 8) = bs ++ encodeVarint val := by
        have h1 := list_set_take_succ curBuf curLen (lastVal.truncate 8) (by omega)
        rw [List.take_of_length_le (by simp; omega)] at h1
        exact h1.trans htake
      refine ⟨⟨rs, by rw [hrv]⟩, ?_⟩
      rw [bv64_ofNat_add_one (by omega), show curLen + 1 = bs.length + (encodeVarint val).length by omega, hset]; rfl

theorem prost_encode_varint_cap_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded encodeVarintAtom pl) :
    AbiCallOk onExit (pl.atomAddr encodeVarintAtom.id) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) := by
  have hvpos : 1 ≤ (encodeVarint val).length := encodeVarint_len_pos val
  let bounds : Prop :=
    vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64
  let tail : SepProp :=
    ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + (encodeVarint val).length))
      (cap - (bs.length + (encodeVarint val).length))
  let hdr : SepProp :=
    ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length)
  refine abiCallOk_pre_materialize_uninit
    (addr := bufPtr + BitVec.ofNat 64 bs.length) (len := (encodeVarint val).length)
    (P := fun rb => ⌜rb.x0 = val ∧ rb.x1 = vecPtr ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗
      ⌜bounds⌝ ∗ hdr ∗ ptsTo bufPtr .full bs ∗ tail)
    (fun rb => by
      dsimp only [prostEncodeVarintCapSpec, SpqrByteVecCapOwn, bounds, hdr, tail]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hfit⟩ => ?_
      refine pure_sepConj_elim_left fun hb => ?_
      have hcapNe : cap ≠ 0 := by omega
      simp only [hcapNe, ↓reduceIte]
      have hsp := uninit_split_at bufPtr bs.length (encodeVarint val).length cap hfit hb.2.2.2.2
      refine Entails.trans (by sep_rw [Entails.of_eq hsp]; sep_perm)
        (AtomSep.sepConj_mono_right _
          (pure_sepConj_intro_left ⟨hx0, hx1, hfit⟩ (pure_sepConj_intro_left hb (Entails.refl _)))))
    (fun initBs hinit => ?_)
  let v4Spec : V4CallSpec SepProp := {
    cc := 0,
    pre := fun args =>
      ⌜args = [.int .w64 val, .int .w64 vecPtr] ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗
      ⌜bounds⌝ ∗ hdr ∗ ptsTo bufPtr .full (bs ++ initBs) ∗ tail,
    post := fun _ _ => SpqrByteVecCapOwn vecPtr bufPtr cap (bs ++ encodeVarint val)
  }
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq
    (checkMem2Reg_empty evFnDead) rfl (by dsimp only [prostEncodeVarintCapSpec]; omega)
    (ev_lowerSound hctx) v4Spec
    (fun rb => by
      dsimp only [v4Spec, readCallConvArgs, spqrProstEncodeVarint_cc]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rb.x0 = val ∧ rb.x1 = vecPtr ∧ bs.length + (encodeVarint val).length ≤ cap⌝ ∗
        ⌜bounds⌝ ∗ hdr ∗ (ptsTo bufPtr .full bs ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full initBs) ∗ tail) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hfit⟩ => ?_
      refine pure_sepConj_elim_left fun hb => ?_
      have hmg := ptsTo_append_at bufPtr bs initBs (by have := hb.2.2.2.2; omega)
      refine pure_sepConj_intro_left
        ⟨by simp [ProofLib.Arm64.V4.Arm64Loc.readMachineRegs, MachineRegs.readGpr, hx0, hx1], hfit⟩ ?_
      refine pure_sepConj_intro_left hb ?_
      sep_rw [Entails.of_eq hmg]; sep_perm)
    (fun _ _ => by dsimp only [v4Spec, prostEncodeVarintCapSpec]; exact Entails.refl _)
    (fun args ab => by
      dsimp only [v4Spec]
      refine pure_sepConj_elim_left fun ⟨hargs, hfit⟩ => ?_
      refine pure_sepConj_elim_left fun hb => ?_
      subst hargs
      have hcapNe : cap ≠ 0 := by omega
      refine bufWitness_intro (F := tail) (hLe := ProofLib.Core.V5.instBufRawLeEmpty _)
        (ev_bufReaches val vecPtr bufPtr cap bs initBs ab hfit hb.2.2.1 hinit)
        (by simp only [ProofLib.Arm64.V5.interpBufMem_arm64_init,
              ProofLib.Arm64.V5.interpBufMem_arm64_nil, AtomSep.sepConj_emp]
            dsimp only [hdr, ptsToU64]; sep_perm)
        (by simp only [ProofLib.Arm64.V5.interpBufMem_arm64_init,
              ProofLib.Arm64.V5.interpBufMem_arm64_nil, AtomSep.sepConj_emp]
            dsimp only [SpqrByteVecCapOwn, tail, ptsToU64]
            simp only [hcapNe, ↓reduceIte, List.length_append]
            exact pure_sepConj_intro_left ⟨hb.1, hfit, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩ (by sep_perm)))

end LibsignalBinary.Proofs.Spqr.ProtoVarint
