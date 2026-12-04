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
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsProst1

/-!
# SPQR v1.6.0 `encode_varint` Pre-Reserved (`LibsignalBinary.Proofs.Spqr.ProtoVarint`)

Exports pure LEB128 helpers and transfers the `0-sorry` pre-reserved `AbiCallOk` contract
`prost_encode_varint_cap_atom_ok` (`prostEncodeVarintCapSpec`) from the byte-and-reloc-shape
identical `Protocol.CodecsProst1.prost_encode_varint_cap_code_ok` via `rebindPlAtom1` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoVarint

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU64 ptsToUninit Reaches StackBelow regsOwn
  sepConj_mono_right sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
)
open Carbon.ObjLink (
  AtomId CodeAtom RelocSite LinkPlacement CodeAtomLoaded rebindPlAtom1
  rebindPlAtom1_atomAddr_caller rebindPlAtom1_atomAddr_callee rebindPlAtom1_veneerAt_caller
  codeAtomRealizesSlice codeAtomRealizesWords singleRelocRealizesWord relocSiteAt
  relaxableAdrpAddAt relaxableGotPairAt relaxableTlsIePairAt
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  encodeVarint encodeVarintAux
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  encodeVarintAtom SpqrByteVecCapOwn prostEncodeVarintCapSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostEncodeVarintVecAtom VecU8CapOwn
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

private def spqrDoReserveId : AtomId :=
  LibsignalBinary.Generated.Spqr.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs9vWyNfiRYgx_4spqrAtomId

private def protoDoReserveId : AtomId :=
  LibsignalBinary.Generated.Protocol.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId

private def remapCall26Atom1 (srcId dstId : AtomId) (r : RelocSite) : RelocSite :=
  { r with target := match r.target with
    | .atom id a => if id == srcId then .atom dstId a else .atom id a
    | t => t }

private theorem relocSiteAt_map_remap (srcId dstId : AtomId) (rels : List RelocSite) (off : Nat) :
    relocSiteAt (rels.map (remapCall26Atom1 srcId dstId)) off =
      (relocSiteAt rels off).map (remapCall26Atom1 srcId dstId) := by
  simp only [relocSiteAt, List.find?_map]; rfl

private theorem relocSiteAt_all_call26 {rels : List RelocSite} {off : Nat} {r : RelocSite}
    (hall : rels.all (fun x => x.kind == .call26) = true)
    (h : relocSiteAt rels off = some r) : r.kind = .call26 :=
  beq_iff_eq.mp (List.all_eq_true.mp hall r (List.mem_of_find?_eq_some h))

private theorem relaxableAdrpAddAt_none_of_call26 (a : CodeAtom) (off : Nat)
    (hall : a.relocs.all (fun x => x.kind == .call26) = true) :
    relaxableAdrpAddAt a off = none := by
  unfold relaxableAdrpAddAt
  cases hr : relocSiteAt a.relocs off with
  | none => rfl
  | some r =>
    have hk := relocSiteAt_all_call26 hall hr
    simp [hk]

private theorem relaxableGotPairAt_none_of_call26 (a : CodeAtom) (off : Nat)
    (hall : a.relocs.all (fun x => x.kind == .call26) = true) :
    relaxableGotPairAt a off = none := by
  unfold relaxableGotPairAt
  cases hr : relocSiteAt a.relocs off with
  | none => rfl
  | some r =>
    have hk := relocSiteAt_all_call26 hall hr
    simp [hk]

private theorem relaxableTlsIePairAt_none_of_call26 (a : CodeAtom) (off : Nat)
    (hall : a.relocs.all (fun x => x.kind == .call26) = true) :
    relaxableTlsIePairAt a off = none := by
  unfold relaxableTlsIePairAt
  cases hr : relocSiteAt a.relocs off with
  | none => rfl
  | some r =>
    have hk := relocSiteAt_all_call26 hall hr
    simp [hk]

private theorem singleRelocRealizesWord_call26_rebindAtom1
    {callerId canonId calleeId canonCalleeId : AtomId} {pl : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r : RelocSite}
    (hne : canonCalleeId ≠ canonId)
    (hk : r.kind = .call26) (ht : r.target = .atom canonCalleeId 0) :
    singleRelocRealizesWord canonId (rebindPlAtom1 pl callerId canonId calleeId canonCalleeId)
        pc off w0 wElf r =
      singleRelocRealizesWord callerId pl pc off w0 wElf
        (remapCall26Atom1 canonCalleeId calleeId r) := by
  simp only [singleRelocRealizesWord, remapCall26Atom1, hk, ht, beq_self_eq_true, ↓reduceIte,
    Carbon.ObjLink.LinkPlacement.resolveTarget, Carbon.ObjLink.LinkPlacement.targetBase,
    Carbon.ObjLink.LinkPlacement.isUndefWeakTarget,
    rebindPlAtom1_atomAddr_callee pl callerId canonId calleeId canonCalleeId hne,
    rebindPlAtom1_veneerAt_caller]

private theorem codeAtomRealizesWords_call26_rebindAtom1
    (callerAtom canonAtom : CodeAtom) (calleeId canonCalleeId : AtomId)
    (pl : LinkPlacement) (base : BitVec 64)
    (hne : canonCalleeId ≠ canonAtom.id)
    (hrelocs : callerAtom.relocs = canonAtom.relocs.map (remapCall26Atom1 canonCalleeId calleeId))
    (hall : canonAtom.relocs.all (fun r => r.kind == .call26 && r.target == .atom canonCalleeId 0) = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords canonAtom
          (rebindPlAtom1 pl callerAtom.id canonAtom.id calleeId canonCalleeId)
          base n off atomRest sliceRest =
        codeAtomRealizesWords callerAtom pl base n off atomRest sliceRest := by
  have hallK_canon : canonAtom.relocs.all (fun r => r.kind == .call26) = true := by
    rw [List.all_eq_true] at hall ⊢
    intro r hr; exact (Bool.and_eq_true _ _ |>.mp (hall r hr)).1
  have hallK_caller : callerAtom.relocs.all (fun r => r.kind == .call26) = true := by
    rw [hrelocs, List.all_map, List.all_eq_true]
    intro r hr; exact (Bool.and_eq_true _ _ |>.mp ((List.all_eq_true.mp hall) r hr)).1
  have hrel_props : ∀ {off r}, relocSiteAt canonAtom.relocs off = some r →
      r.kind = .call26 ∧ r.target = .atom canonCalleeId 0 := by
    intro off r hr
    simpa [Bool.and_eq_true, beq_iff_eq] using
      List.all_eq_true.mp hall r (List.mem_of_find?_eq_some hr)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro off atomRest sliceRest
    cases n with
    | zero => rfl
    | succ k =>
      cases k with
      | zero =>
        simp only [codeAtomRealizesWords, hrelocs, relocSiteAt_map_remap]
        cases hr : relocSiteAt canonAtom.relocs off with
        | none => rfl
        | some r =>
          rcases hrel_props hr with ⟨hk, ht⟩
          simp only [Option.map_some]
          exact singleRelocRealizesWord_call26_rebindAtom1 hne hk ht
      | succ k' =>
        simp only [codeAtomRealizesWords,
          relaxableAdrpAddAt_none_of_call26 canonAtom off hallK_canon,
          relaxableAdrpAddAt_none_of_call26 callerAtom off hallK_caller,
          relaxableGotPairAt_none_of_call26 canonAtom off hallK_canon,
          relaxableGotPairAt_none_of_call26 callerAtom off hallK_caller,
          relaxableTlsIePairAt_none_of_call26 canonAtom off hallK_canon,
          relaxableTlsIePairAt_none_of_call26 callerAtom off hallK_caller,
          hrelocs, relocSiteAt_map_remap]
        have htail := ih (k' + 1) (by omega) (off + 4) (atomRest.drop 4) (sliceRest.drop 4)
        cases hr : relocSiteAt canonAtom.relocs off with
        | none => simp only [Option.map_none, htail]
        | some r =>
          rcases hrel_props hr with ⟨hk, ht⟩
          simp only [Option.map_some, singleRelocRealizesWord_call26_rebindAtom1 hne hk ht, htail]

private theorem codeAtomLoaded_encodeVarint_rebind (pl : LinkPlacement) :
    CodeAtomLoaded encodeVarintAtom pl ⊢
      CodeAtomLoaded prostEncodeVarintVecAtom
        (rebindPlAtom1 pl encodeVarintAtom.id prostEncodeVarintVecAtom.id
          spqrDoReserveId protoDoReserveId) := by
  have hbytes : encodeVarintAtom.bytes = prostEncodeVarintVecAtom.bytes := rfl
  have hrelocs : encodeVarintAtom.relocs =
      prostEncodeVarintVecAtom.relocs.map (remapCall26Atom1 protoDoReserveId spqrDoReserveId) := by
    decide
  have hall : prostEncodeVarintVecAtom.relocs.all
      (fun r => r.kind == .call26 && r.target == .atom protoDoReserveId 0) = true := by decide
  have hne : protoDoReserveId ≠ prostEncodeVarintVecAtom.id := by decide
  have halign : encodeVarintAtom.align = prostEncodeVarintVecAtom.align := rfl
  unfold CodeAtomLoaded
  apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  refine Entails.trans ?_ (sepExists_intro _ slice)
  rw [rebindPlAtom1_atomAddr_caller]
  refine pure_sepConj_intro_left ?_ Entails.rfl
  unfold codeAtomRealizesSlice at hreal ⊢
  dsimp only at hreal ⊢
  rw [rebindPlAtom1_atomAddr_caller, ← hbytes, ← halign,
    codeAtomRealizesWords_call26_rebindAtom1 encodeVarintAtom prostEncodeVarintVecAtom
      spqrDoReserveId protoDoReserveId pl (pl.atomAddr encodeVarintAtom.id) hne hrelocs hall]
  simp only [hrelocs, List.all_map, Function.comp_def, remapCall26Atom1,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hreal ⊢
  exact hreal

theorem prost_encode_varint_cap_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded encodeVarintAtom pl) :
    AbiCallOk onExit (pl.atomAddr encodeVarintAtom.id) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) := by
  let pl' := rebindPlAtom1 pl encodeVarintAtom.id prostEncodeVarintVecAtom.id
    spqrDoReserveId protoDoReserveId
  have hcode' : ctx ⊢ CodeAtomLoaded prostEncodeVarintVecAtom pl' :=
    Entails.trans hctx (codeAtomLoaded_encodeVarint_rebind pl)
  have hbase := LibsignalBinary.Proofs.Protocol.CodecsProst1.prost_encode_varint_cap_code_ok
    (onExit := onExit) val vecPtr bufPtr cap bs hcode'
  rw [rebindPlAtom1_atomAddr_caller] at hbase
  intro rb k hsp hk
  dsimp only [prostEncodeVarintCapSpec, LibsignalBinary.Proofs.Protocol.CodecsProstSpecs.prostEncodeVarintCapSpec] at hbase ⊢
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hbase rb k hsp hk))
  · apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
    apply pure_sepConj_elim_left; intro ⟨hx0, hx1, hfit⟩
    unfold SpqrByteVecCapOwn VecU8CapOwn
    apply pure_sepConj_elim_left; intro ⟨hvec24, hle, hcap63, hbufNe, hbufBd⟩
    have hvpos : 1 ≤ (encodeVarint val).length := encodeVarint_len_pos val
    have hpos : 0 < cap := by omega
    have hne0 : cap ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨hx0, hx1, hfit⟩
      (pure_sepConj_intro_left ⟨hvec24, hle, hpos, hcap63, hbufNe, hbufBd⟩ Entails.rfl)
  · intro pc'
    apply sepConj_mono_right; apply Carbon.sepExists_mono; intro rb'
    apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
    unfold SpqrByteVecCapOwn VecU8CapOwn
    apply pure_sepConj_elim_left; intro ⟨hvec24, hle, hpos, hcap63, hbufNe, hbufBd⟩
    have hne0 : cap ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨hvec24, hle, hcap63, hbufNe, hbufBd⟩ Entails.rfl

end LibsignalBinary.Proofs.Spqr.ProtoVarint
