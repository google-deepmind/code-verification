/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdate -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.Sha2V5HaclSha256UpdateLastDecomp
import GeneratedLean.VDec.Sha2V5HaclHash256Decomp

/-! # Verification of `sha256_update_last` & `hash_256` (`Crypto.Sha2.HaclApi`)
Completes the 6-function `libcrux_sha2::hacl` SHA-256 verification suite via ProofLib V5 (`LibsignalBinary`). -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.HaclApi

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Reaches
  emp ptsTo ptsToUninit Entails ptsTo_append ptsTo_uninit_of_full
  sepConj_assoc sepConj_mono_right sepExists_elim sepExists_intro sepExists_sepConj_left
  pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded roDataAtomLoaded_noRelocs)
open CryptoGames.HMAC (ShaState sha256IV chunks64 sha256With)
open VerifiedLibraries.MuslRust (memcpyAtom memcpySpec memcpy_sym_ok)
open LibsignalBinary.Generated.Crypto (
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtomId
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom
  libcrux_sha2_cst16_offe0Atom libcrux_sha2_cst16_offf0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (sha256CompressState)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclPure (
  shaStateBytes length_shaStateBytes chunks64_of_length_lt chunks64_exact_one
  chunks64_take_succ_blocks sha256With_length haclPadTail haclUpdateLastState
  haclPadTail_length_lt56 haclPadTail_length_ge56 haclHash256Pure_eq_sha256With
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdate (
  haclSha256UpdateSpec hacl_sha256_update_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase (
  haclSha256UpdateLastSym haclHash256Sym HaclSha256Placement HaclSha256LoadedCtx
  setWidth32_64 simdRev32Word simdRev32_128 bytes32_chunks2 shaStateBytes_rev32_pair_eq
  leBytes64_rev64_eq_toBEBytes_8 lsr6_zext32_of_lt32 add64_lsr6_eq pos_div64_beq_zero_false
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.Sha2V5HaclSha256UpdateLastDecomp (
  sha2HaclSha256UpdateLast_cc sha2HaclSha256UpdateLast_ccTable
  sha2HaclSha256UpdateLast_hints sha2HaclSha256UpdateLast_l1
)
open GeneratedLean.VDec.Sha2V5HaclHash256Decomp (
  sha2HaclHash256_cc sha2HaclHash256_ccTable
  sha2HaclHash256_hints sha2HaclHash256_l1
)

/-! ## Shared V5 Helpers -/

private def markDeadHints (deadOffs : List Nat) (liveSyms : List SymId) (h : Arm64AtomHints) : Arm64AtomHints :=
  { h with
    blocks := h.blocks.map fun b => if deadOffs.contains b.off then { b with dead := true } else b
    callees := h.callees.filter fun c => liveSyms.contains c.sym
    syms := [] }

private def markDeadFn (deadOffs : List Nat) (h : Arm64AtomHints) (fn : V4Fn) : V4Fn :=
  { fn with
    blocks := (h.blocks.zip fn.blocks).map fun (bh, b) =>
      if deadOffs.contains bh.off then { b with ops := [], term := .unreachable } else b }

private def liveCallRelocsIn (atom : AtomSep.ObjLink.CodeAtom) (hints : Arm64AtomHints) (allowed : List Nat) : Bool :=
  atom.relocs.all fun r =>
    if r.kind == .call26 || r.kind == .jump26 then
      if hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))
      then allowed.contains r.offset else true
    else true

private theorem atomLiveVeneers_of_offsets {ctx : SepProp} {pl : LinkPlacement}
    (atom : AtomSep.ObjLink.CodeAtom) (hints : Arm64AtomHints) (allowed : List Nat)
    (hchk : liveCallRelocsIn atom hints allowed = true)
    (hnone : ∀ off ∈ allowed, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomLiveVeneersLoaded atom hints pl := by
  refine Entails.trans (by sep_cancel : ctx ⊢ emp) (atomLiveVeneersLoaded_of_relocs fun r hmem hkind hlive => ?_)
  have hr := List.all_eq_true.mp hchk r hmem
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hkind with h | h <;> simp [h]
  obtain ⟨b, hb_mem, hb_dead, hb_lo, hb_hi⟩ := hlive
  have hl : hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hb_mem, by simp [hb_dead, hb_lo, hb_hi]⟩
  simp only [hk, hl, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hr
  exact hnone r.offset hr

private theorem linkSingleLiveFn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {atom : AtomSep.ObjLink.CodeAtom} {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {l1 l2 : V4Fn} {maxCalleeStack : Nat} {entrySym : SymId}
    (hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hConvEq : ext.callConvs = ccTable) (hEntryAddr : ext.symAddr entrySym = pl.atomAddr atom.id)
    (hStackEq : stackOf entrySym = hints.frameSize + maxCalleeStack)
    (hL2 : l2 = ProofLib.V4.L2.raiseFn .erased l1 ProofLib.V4.L2.L2Hints.default)
    (hCc0 : ccTable.lookup 0 = some cc) (hCcFn : ccTable.lookup l1.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hNoTls : fnUsesTlsBase l1 = false) (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hAtomOk : checkArm64Atom atom ccTable hints l1 = true)
    (hStackLe : ∀ d ∈ hints.callees, stackOf d.sym ≤ maxCalleeStack)
    (hTarget : ∀ d ∈ hints.callees, d.flavor = .sysv ∧ pl.isUndefWeakTarget d.target = false ∧
      pl.resolveTarget d.target d.addend = ext.symAddr d.sym)
    (hDataRefs : ∀ d ∈ hints.dataRefs, ext.symAddr d.sym + BitVec.ofInt 64 d.symAddend =
      pl.resolveTarget d.target d.addend := by intro _ h; cases h)
    (hNoJump : atom.relocs.all (fun r => r.kind != .jump26) = true := by decide +kernel)
    (hEmpty : hints.indCallees = [] ∧ hints.gotPairs = [] ∧ hints.tlsDescRefs = [] ∧
      hints.indCalls = [] ∧ hints.gotRefs = [] ∧ hints.syms = [] ∧
      hints.tailAllocCallees = [] ∧ hints.indCalleesExt = [] ∧
      hints.tailAllocIndCallees = [] ∧ hints.jumpTablesExt = [] := by
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hNoStxr : ProofLib.V4.fnHasNoStoreExcl l1 = true := by decide +kernel) :
    Arm64ProgLinked onExit ctx
      (MidProg.empty.add entrySym { fn := l2, cc := 0, abPred := FrameChunksAbLayout hints.frameSize hints.chunks })
      ext stackOf .sysv := by
  rcases hEmpty with ⟨hInd, hGot, hTls, hIndC, hGotR, hSyms, hTA, hIE, hTI, hJT⟩
  refine (arm64ProgLinked_empty hExtSound).add (cc := cc) (by rw [hConvEq]; exact hCc0)
    fun envCtx hSym _ _ hEnvCalls => ?_
  dsimp only; subst hL2; rw [hEntryAddr, hStackEq]
  refine Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnLo := l1)
    rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx ‹SepPersistent ctx› l1
      ProofLib.V4.L2.L2Hints.default (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch)) ?_
  exact arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit atom pl ctx
    ccTable cc hints l1 envCtx maxCalleeStack (fun d => stackOf d.sym)
    hCcFn hPres hNoTls hCode hVen hAtomOk hStackLe
    (fun desc calleeCc sig spec hmem hlk hsig hcall => by
      obtain ⟨hflv, hweak, hres⟩ := hTarget desc hmem
      refine ⟨hweak, ?_⟩; rw [hres]
      exact hEnvCalls desc.sym desc.ccId calleeCc sig spec (by rw [hConvEq]; exact hlk)
        (by rw [← hflv]; exact hsig) hcall)
    (hDataRefs := fun d hd => by rw [hSym]; exact hDataRefs d hd)
    (hIndStackLe := fun d hd => by rw [hInd] at hd; cases hd)
    (hCallsInd := fun d _ _ _ _ hd => by rw [hInd] at hd; cases hd)
    (hGotPairs := fun d hd => by rw [hGot] at hd; cases hd)
    (hTlsDescRefs := fun d hd => by rw [hTls] at hd; cases hd)
    (hTailTop := Or.inr (Or.inl hNoJump))
    (hIndCalls := fun d _ _ _ hd => by rw [hIndC] at hd; cases hd)
    (hGotRefs := fun d hd => by rw [hGotR] at hd; cases hd)
    (hSyms := fun d hd => by rw [hSyms] at hd; cases hd)
    (hNoTailAlloc := fun d hd => by rw [hTA] at hd; cases hd)
    (hNoIndExt := fun d hd => by rw [hIE] at hd; cases hd)
    (hNoTailInd := hTI)
    (hJumpTablesExt := fun d hd => by rw [hJT] at hd; cases hd)
    (hNoStxr := hNoStxr)

private theorem entails_elim_pre {ctx R S G : SepProp} {P Q : Prop}
    (h : P → Q → (ctx ∗ R ∗ S) ⊢ G) : ((ctx ∗ ⌜P⌝ ∗ R) ∗ ⌜Q⌝ ∗ S) ⊢ G := by
  refine Entails.trans (by sep_perm : ((ctx ∗ ⌜P⌝ ∗ R) ∗ ⌜Q⌝ ∗ S) ⊢ ⌜P⌝ ∗ (⌜Q⌝ ∗ (ctx ∗ R ∗ S))) ?_
  exact AtomSep.pure_sepConj_elim_left fun hp => AtomSep.pure_sepConj_elim_left fun hq => h hp hq

private theorem ptsTo_take_drop_eq (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {k : Nat} (hk : k ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  conv_lhs => rw [← List.take_append_drop k bs]
  rw [ptsTo_append (by rw [List.length_take_of_le hk, List.length_drop]; omega), List.length_take_of_le hk]

private def sha256UpdatePre (x : BitVec 64 × Dfrac × List (BitVec 8) × BitVec 64 × ShaState) :
    List (BitVec 64) → SepProp
  | [x0, x1, x2, x3] =>
    let (blkA, dqBlk, bs, stA, st) := x
    ⌜x0 = blkA ∧ x1.toNat = bs.length ∧ 64 ≤ bs.length ∧ blkA.toNat + bs.length ≤ 2 ^ 64 ∧
      x2 = stA ∧ 8 ≤ x3.toNat ∧ stA.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo blkA dqBlk bs ∗ ptsTo stA .full (shaStateBytes st)
  | _ => ⌜False⌝

private def sha256UpdatePost (x : BitVec 64 × Dfrac × List (BitVec 8) × BitVec 64 × ShaState)
    (_ _ : List (BitVec 64)) : SepProp :=
  let (blkA, dqBlk, bs, stA, st) := x
  ptsTo blkA dqBlk bs ∗ ptsTo stA .full (shaStateBytes (sha256CompressState st (bs.take 64)))

private def sha256UpdateV4Spec (ccId : CallConvId)
    (x : BitVec 64 × Dfrac × List (BitVec 8) × BitVec 64 × ShaState) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 4 0 (sha256UpdatePre x) (sha256UpdatePost x)

/-! ## 1. `libcrux_sha2::hacl::sha256_update_last` (`74` Instructions, ProofLib V5) -/

/-- `AbiSpec` for `libcrux_sha2::hacl::sha256_update_last(totlen, remLen, rem, st)` (`stackNeed := 352`). -/
@[expose] def haclSha256UpdateLastSpec (totlen remLen : Nat)
    (remA : BitVec 64) (dqRem : Dfrac) (slice : List (BitVec 8))
    (stA : BitVec 64) (st : ShaState) : AbiSpec where
  stackNeed := 352
  pre := fun rb =>
    ⌜rb.x0.toNat = totlen ∧ remLen ≤ 64 ∧ rb.x1.truncate 32 = BitVec.ofNat 32 remLen ∧
      rb.x2 = remA ∧ rb.x3.toNat = slice.length ∧ remLen ≤ slice.length ∧
      remA.toNat + slice.length ≤ 2 ^ 64 ∧
      rb.x4 = stA ∧ 8 ≤ rb.x5.toNat ∧ stA.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo remA dqRem slice ∗ ptsTo stA .full (shaStateBytes st)
  post := fun _ _ =>
    ptsTo remA dqRem slice ∗
    ptsTo stA .full (shaStateBytes
      (haclUpdateLastState sha256CompressState totlen (slice.take remLen) st))

#derive_abi_frames haclSha256UpdateLastSpec

private theorem toBEBytes_8_length (w : BitVec 64) : (CryptoGames.HMAC.toBEBytes 8 w).length = 8 := by
  simp [CryptoGames.HMAC.toBEBytes]

private theorem lsl3_rev64_bytes {x : BitVec 64} {totlen : Nat} (hx : x.toNat = totlen) :
    leBytes64 (rev64 (x <<< 3)) = CryptoGames.HMAC.toBEBytes 8 (BitVec.ofNat 64 (8 * totlen)) := by
  rw [show x <<< 3 = BitVec.ofNat 64 (8 * totlen) by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hx, Nat.shiftLeft_eq]; rw [Nat.mul_comm],
    leBytes64_rev64_eq_toBEBytes_8]

private theorem ptsTo_rep_split (p : BitVec 64) {n m : Nat} (h : n + m ≤ 2 ^ 64) :
    ptsTo p .full (List.replicate (n + m) 0#8) =
      (ptsTo p .full (List.replicate n 0#8) ∗ ptsTo (p + BitVec.ofNat 64 n) .full (List.replicate m 0#8)) := by
  rw [List.replicate_add, ptsTo_append (by simp; omega), List.length_replicate]

private theorem zero128_merge8 (p : BitVec 64) {remLen : Nat} (h : remLen ≤ 128) :
    (ptsTo p .full (leBytes128 0#128) ∗ ptsTo (p + 16#64) .full (leBytes128 0#128) ∗
     ptsTo (p + 32#64) .full (leBytes128 0#128) ∗ ptsTo (p + 48#64) .full (leBytes128 0#128) ∗
     ptsTo (p + 64#64) .full (leBytes128 0#128) ∗ ptsTo (p + 80#64) .full (leBytes128 0#128) ∗
     ptsTo (p + 96#64) .full (leBytes128 0#128) ∗ ptsTo (p + 112#64) .full (leBytes128 0#128)) =
    (ptsTo p .full (List.replicate remLen 0#8) ∗ ptsTo (p + BitVec.ofNat 64 remLen) .full (List.replicate (128 - remLen) 0#8)) := by
  rw [show leBytes128 0#128 = List.replicate 16 0#8 by decide +kernel]
  have h128 : ptsTo p .full (List.replicate 128 0#8) =
      (ptsTo p .full (List.replicate remLen 0#8) ∗ ptsTo (p + BitVec.ofNat 64 remLen) .full (List.replicate (128 - remLen) 0#8)) := by
    conv_lhs => rw [show (128 : Nat) = remLen + (128 - remLen) by omega]
    rw [ptsTo_rep_split p (by omega)]
  rw [← h128, show (128 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))) from rfl]
  iterate 7 (rw [ptsTo_rep_split _ (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem padTail_split (p : BitVec 64) {remLen : Nat} (h64 : remLen ≤ 64) :
    let off := if remLen < 56 then 56 else 120
    ptsTo (p + BitVec.ofNat 64 remLen) .full (List.replicate (128 - remLen) 0#8) =
    (ptsTo (p + BitVec.ofNat 64 remLen) .full [0#8] ∗
     ptsTo (p + BitVec.ofNat 64 (remLen + 1)) .full (List.replicate (off - 1 - remLen) 0#8) ∗
     ptsTo (p + BitVec.ofNat 64 off) .full (leBytes64 0#64) ∗
     ptsTo (p + 64#64) .full (List.replicate (if remLen < 56 then 64 else 0) 0#8)) := by
  dsimp only; by_cases h56 : remLen < 56 <;> simp only [h56, ↓reduceIte]
  · rw [show 128 - remLen = 1 + ((55 - remLen) + (8 + 64)) by omega]
    iterate 3 (rw [ptsTo_rep_split _ (by omega)])
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, show remLen + 1 + (55 - remLen) = 56 by omega,
      show (56 : Nat) + 8 = 64 by rfl, show List.replicate 8 0#8 = leBytes64 0#64 by decide +kernel,
      show List.replicate 1 0#8 = [0#8] from rfl]
  · rw [show 128 - remLen = 1 + ((119 - remLen) + 8) by omega]
    iterate 2 (rw [ptsTo_rep_split _ (by omega)])
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, show remLen + 1 + (119 - remLen) = 120 by omega,
      show List.replicate 8 0#8 = leBytes64 0#64 by decide +kernel, show List.replicate 1 0#8 = [0#8] from rfl,
      List.replicate_zero, AtomSep.ptsTo_nil, AtomSep.sepConj_emp]

private theorem padTail_merge (p a0 : BitVec 64) {totlen remLen : Nat} {rem : List (BitVec 8)}
    (hx0 : a0.toNat = totlen) (hrem_len : rem.length = remLen) (h64 : remLen ≤ 64) :
    let off := if remLen < 56 then 56 else 120
    (ptsTo p .full rem ∗ ptsTo (p + BitVec.ofNat 64 remLen) .full [0x80#8] ∗
     ptsTo (p + BitVec.ofNat 64 (remLen + 1)) .full (List.replicate (off - 1 - remLen) 0#8) ∗
     ptsTo (p + BitVec.ofNat 64 off) .full (leBytes64 (rev64 (a0 <<< 3)))) =
    ptsTo p .full (haclPadTail totlen rem) := by
  dsimp only [haclPadTail]; rw [hrem_len]
  by_cases h56 : remLen < 56 <;> simp only [h56, ↓reduceIte] <;>
  · rw [lsl3_rev64_bytes hx0, List.append_assoc, List.append_assoc,
        ptsTo_append (by simp [hrem_len, toBEBytes_8_length]; omega), hrem_len,
        ptsTo_append (by simp [toBEBytes_8_length]; omega), List.length_singleton,
        ptsTo_append (by simp [toBEBytes_8_length]; omega), List.length_replicate]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    first | rw [show remLen + 1 + (55 - remLen) = 56 by omega]
          | rw [show remLen + 1 + (119 - remLen) = 120 by omega]

private def updateLastLiveHints : Arm64AtomHints :=
  markDeadHints [0xe0, 0xf8, 0x114] [0, 1] sha2HaclSha256UpdateLast_hints

private def updateLastLiveL1 : V4Fn :=
  markDeadFn [0xe0, 0xf8, 0x114] sha2HaclSha256UpdateLast_hints sha2HaclSha256UpdateLast_l1

private def updateLastLiveL2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased updateLastLiveL1 ProofLib.V4.L2.L2Hints.default

private theorem updateLastLive_atom_ok :
    checkArm64Atom rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom
      sha2HaclSha256UpdateLast_ccTable updateLastLiveHints updateLastLiveL1 = true := by decide +kernel

private theorem updateLastLive_noTls : fnUsesTlsBase updateLastLiveL1 = false := by decide +kernel

private theorem updateLastLive_venChk :
    liveCallRelocsIn rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom
      updateLastLiveHints [0x60, 0xa4, 0xc4] = true := by decide +kernel

private theorem updateLastLive_callees_eq :
    updateLastLiveHints.callees =
      [{ sym := 0, target := .sym "memcpy" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv },
       { sym := 1, target := .atom rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtomId 0, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv }] := by
  decide +kernel

private def updateLastSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "memcpy"
  | 1 => pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtomId
  | 99 => pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom.id
  | _ => 0#64

private def updateLastStackOf : SymId → Nat | 0 => 0 | 1 => 160 | 99 => 352 | _ => 0

private def memcpyPre (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
    ⌜dstBs.length = x2.toNat ∧ srcBs.length = x2.toNat ∧
      x0.toNat + x2.toNat ≤ 2 ^ 64 ∧ x1.toNat + x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsTo x0 .full dstBs ∗ ptsTo x1 dq srcBs
  | _ => ⌜False⌝

private def memcpyPost (dq : Dfrac) (srcBs : List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0, x1, _], [r0] => ptsTo x0 .full srcBs ∗ ptsTo x1 dq srcBs ∗ ⌜r0 = x0⌝
  | _, _ => ⌜False⌝

private def updateLastExt (pl : LinkPlacement) (dqRem : Dfrac) (remLen : Nat) (rem : List (BitVec 8)) : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty (updateLastSymAddr pl) sha2HaclSha256UpdateLast_ccTable)
    |>.withCall 0 1 (mkV4GprSpec 1 3 1 (memcpyPre dqRem (List.replicate remLen 0#8) rem) (memcpyPost dqRem rem)))
    |>.withCallFam 1 2 (sha256UpdateV4Spec 2)

private def updateLastPre (totlen remLen : Nat) (remA : BitVec 64) (dqRem : Dfrac)
    (slice : List (BitVec 8)) (stA : BitVec 64) (st : ShaState) : List (BitVec 64) → SepProp
  | [x0, x1, x2, x3, x4, x5] =>
    ⌜x0.toNat = totlen ∧ remLen ≤ 64 ∧ x1.truncate 32 = BitVec.ofNat 32 remLen ∧
      x2 = remA ∧ x3.toNat = slice.length ∧ remLen ≤ slice.length ∧
      remA.toNat + slice.length ≤ 2 ^ 64 ∧
      x4 = stA ∧ 8 ≤ x5.toNat ∧ stA.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo remA dqRem slice ∗ ptsTo stA .full (shaStateBytes st)
  | _ => ⌜False⌝

private def updateLastPost (totlen remLen : Nat) (remA : BitVec 64) (dqRem : Dfrac)
    (slice : List (BitVec 8)) (stA : BitVec 64) (st : ShaState) (_ _ : List (BitVec 64)) : SepProp :=
  ptsTo remA dqRem slice ∗
  ptsTo stA .full (shaStateBytes (haclUpdateLastState sha256CompressState totlen (slice.take remLen) st))

section UpdateLastOk
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (totlen remLen : Nat) (remA : BitVec 64) (dqRem : Dfrac) (slice : List (BitVec 8))
  (stA : BitVec 64) (st : ShaState)

theorem hacl_sha256_update_last_sym_ok
    (hpl : HaclSha256Placement pl) (hhacl : ctx ⊢ HaclSha256LoadedCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr haclSha256UpdateLastSym) ctx
      (haclSha256UpdateLastSpec totlen remLen remA dqRem slice stA st) := by
  rw [hpl.sym_sha256_update_last]
  have hcode_last : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom pl :=
    Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hcode_upd : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl :=
    Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hven_last := atomLiveVeneers_of_offsets (ctx := ctx) (pl := pl) _ _ [0x60, 0xa4, 0xc4]
    updateLastLive_venChk (fun off hoff => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl
      · exact hpl.ven_last_memcpy
      · exact hpl.ven_last_update1
      · exact hpl.ven_last_update2)
  let rem := slice.take remLen
  have hExtSound : Arm64ExtSound onExit ctx (updateLastExt pl dqRem remLen rem) updateLastStackOf .sysv := by
    unfold updateLastExt sha256UpdateV4Spec
    refine arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun ⟨blkA, dqBlk, bs, stA', st'⟩ => haclSha256UpdateSpec blkA dqBlk bs stA' st')
      (arm64ExtSound_withCall_abiCallOk_gpr
        (arm64ExtSound_empty (updateLastSymAddr pl) sha2HaclSha256UpdateLast_ccTable updateLastStackOf)
        (by change sha2HaclSha256UpdateLast_ccTable.lookup 1 = _; decide +kernel) (Nat.le_refl _)
        (fun rb => by dsimp only [memcpyPre, aapcs64GprVals, memcpySpec]; exact Entails.rfl)
        (fun rb rb' => by dsimp only [memcpyPost, aapcs64GprVals, memcpySpec]; exact Entails.rfl)
        (AbiCallOk.mono_ctx hmemcpy_code (memcpy_sym_ok dqRem (List.replicate remLen 0#8) rem hsym_memcpy)))
      (by change sha2HaclSha256UpdateLast_ccTable.lookup 2 = _; decide +kernel) (fun _ => Nat.le_refl _)
      (fun ⟨blkA, dqBlk, bs, stA', st'⟩ rb => by
        dsimp only [sha256UpdatePre, aapcs64GprVals, haclSha256UpdateSpec]; exact Entails.rfl)
      (fun ⟨blkA, dqBlk, bs, stA', st'⟩ rb rb' => by
        dsimp only [sha256UpdatePost, aapcs64GprVals, haclSha256UpdateSpec]; exact Entails.rfl)
      (fun ⟨blkA, dqBlk, bs, stA', st'⟩ => hacl_sha256_update_atom_ok blkA dqBlk bs stA' st' hcode_upd)
  have hLinked := linkSingleLiveFn (entrySym := 99) (maxCalleeStack := 160)
    (l1 := updateLastLiveL1) (l2 := updateLastLiveL2) (hints := updateLastLiveHints)
    hExtSound rfl rfl rfl rfl (by change sha2HaclSha256UpdateLast_ccTable.lookup 0 = _; decide +kernel) rfl (fun _ h => h)
    updateLastLive_noTls hcode_last hven_last updateLastLive_atom_ok
    (fun d hd => by rw [updateLastLive_callees_eq] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
                    rcases hd with rfl | rfl <;> decide +kernel)
    (fun d hd => by rw [updateLastLive_callees_eq] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
                    rcases hd with rfl | rfl <;>
                      simp [updateLastExt, Arm64EnvCtx.empty, updateLastSymAddr,
                            AtomSep.ObjLink.LinkPlacement.resolveTarget,
                            AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget])
  change AbiCallOk onExit ((updateLastExt pl dqRem remLen rem).symAddr 99) ctx _
  refine abiCallOk_of_wpProgCall_gpr hLinked (sym := 99) (ccId := 0) (nArgs := 6) (nRets := 0) (tp := 0#64)
    (by change sha2HaclSha256UpdateLast_ccTable.lookup 0 = _; decide +kernel) (Nat.le_refl _)
    (updateLastPre totlen remLen remA dqRem slice stA st)
    (updateLastPost totlen remLen remA dqRem slice stA st)
    (fun rb => by dsimp only [haclSha256UpdateLastSpec, updateLastPre, aapcs64GprVals]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [haclSha256UpdateLastSpec, updateLastPost, aapcs64GprVals]; exact Entails.rfl)
    (fun xs hlen => ?_)
  match xs with
  | [a0, a1, a2, a3, a4, a5] =>
    dsimp only [updateLastPre, updateLastPost, List.map]
    prog_inline; intro ab _
    prog_alloca_split (ab 0) into [16, 16, 16, 16, 16, 16, 16, 16]
    refine entails_elim_pre fun hp hbnd_ab => ?_
    rcases hp with ⟨hx0_tot, hrem64, hx1_w, hx2, hx3_len, hrem_le, hbnd_rem, hx4, hx5_ge8, hbnd_st⟩
    subst hx2 hx4
    dsimp only [AllocaSlot.size] at hbnd_ab
    have hzext_rem : (a1.truncate 32).zeroExtend 64 = BitVec.ofNat 64 remLen := by rw [hx1_w]; bv_omega
    prog_enter; prog_steps_block; prog_branch_false
    rw [hzext_rem]; prog_enter; prog_steps_block; prog_branch_false
    have hrem_len : rem.length = remLen := List.length_take_of_le hrem_le
    refine Entails.trans (by
      rw [ptsTo_take_drop_eq a2 dqRem slice hrem_le (by omega),
          show Val.encodeLE MemW.w128 (Val.v128 0#128) = leBytes128 0#128 from rfl,
          ← zero128_merge8 (ab 0) (remLen := remLen) (by omega)]
      sep_perm :
        _ ⊢ ctx ∗ (ptsTo (ab 0) .full (List.replicate remLen 0#8) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 remLen) .full (List.replicate (128 - remLen) 0#8)) ∗
            ptsTo a2 dqRem rem ∗ ptsTo (a2 + BitVec.ofNat 64 remLen) dqRem (slice.drop remLen) ∗
            ptsTo a4 .full (shaStateBytes st)) ?_
    prog_enter; prog_steps_block; rw [hzext_rem]
    have hmc : (updateLastExt pl dqRem remLen rem).calls 0 1
        (mkV4GprSpec 1 3 1 (memcpyPre dqRem (List.replicate remLen 0#8) rem) (memcpyPost dqRem rem)) :=
      Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_self _ _ _ _)
    prog_ext_call! hmc => r0
    · refine ⟨by rw [List.length_replicate]; bv_omega, by rw [hrem_len]; bv_omega, by bv_omega, by bv_omega⟩
    prog_steps_block; prog_branch_false
    rw [padTail_split (ab 0) hrem64]
    prog_enter; prog_steps_block
    have haddU_56 : evalOvfPred OvfPred.addU W.w32
        (BitVec.truncate 32 (BitVec.ofNat 64 remLen) - 56#32) 65#32 = decide (remLen < 56) := by
      dsimp only [evalOvfPred, W.bits]
      simp only [BitVec.truncate, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      by_cases h56 : remLen < 56 <;> simp [h56] <;> omega
    rw [show (if (!evalOvfPred OvfPred.addU W.w32 (BitVec.truncate 32 (BitVec.ofNat 64 remLen) - 56#32) 65#32) = true
        then 120#64 else 56#64) = BitVec.ofNat 64 (if remLen < 56 then 56 else 120) by
      rw [haddU_56]; by_cases h56 : remLen < 56 <;> simp [h56]]
    prog_steps_block
    let pad := haclPadTail totlen rem
    let blk0 := pad.take 64
    let blk1 := if remLen < 56 then List.replicate 64 0#8 else pad.drop 64
    have hblk_lens : blk0.length = 64 ∧ blk1.length = 64 ∧
        (ptsTo (ab 0) .full pad ∗
          ptsTo (ab 0 + 64#64) .full (List.replicate (if remLen < 56 then 64 else 0) 0#8)) =
        (ptsTo (ab 0) .full blk0 ∗ ptsTo (ab 0 + 64#64) .full blk1) := by
      by_cases h56 : remLen < 56
      · have hp : pad.length = 64 := haclPadTail_length_lt56 totlen (by rw [hrem_len]; exact h56)
        simp only [blk0, blk1, h56, ↓reduceIte, List.take_of_length_le (le_of_eq hp), List.length_replicate, hp, and_self]
      · have hp : pad.length = 128 := haclPadTail_length_ge56 totlen (by rw [hrem_len]; omega) (by rw [hrem_len]; exact hrem64)
        simp only [blk0, blk1, h56, ↓reduceIte, List.length_take_of_le (by omega : 64 ≤ pad.length),
          List.length_drop, hp, List.replicate_zero, AtomSep.ptsTo_nil, AtomSep.sepConj_emp, true_and]
        exact ptsTo_take_drop_eq (ab 0) .full pad (by omega) (by omega)
    refine Entails.trans (by
      rw [show Val.encodeLE MemW.w64 (Val.int W.w64 (bvBswap W.w64 (a0 <<< 3))) = leBytes64 (rev64 (a0 <<< 3)) from rfl,
          show Val.encodeLE MemW.w8 (Val.int W.w8 128#8) = [0x80#8] from rfl,
          ← hblk_lens.2.2, ← padTail_merge (ab 0) a0 hx0_tot hrem_len hrem64]
      sep_perm :
        _ ⊢ ctx ∗ (ptsTo (ab 0) .full blk0 ∗ ptsTo (ab 0 + 64#64) .full blk1) ∗
            ptsTo a2 dqRem rem ∗ ptsTo (a2 + BitVec.ofNat 64 remLen) dqRem (slice.drop remLen) ∗
            ptsTo a4 .full (shaStateBytes st)) ?_
    prog_ext_call! (Arm64EnvCtx.withCallFam_self _ _ _ _ (ab 0, Dfrac.full, blk0, a4, st)) => _
    · exact ⟨rfl, by rw [hblk_lens.1]; rfl, by omega, by omega, rfl, hx5_ge8, hbnd_st⟩
    have hmerge128 : (ptsTo (ab 0) .full blk0 ∗ ptsTo (ab 0 + 64#64) .full blk1) = ptsTo (ab 0) .full (blk0 ++ blk1) := by
      have h := ptsTo_append (addr := ab 0) (dq := .full) (bs1 := blk0) (bs2 := blk1)
        (by rw [hblk_lens.1, hblk_lens.2.1]; omega)
      rw [hblk_lens.1] at h; exact h.symm
    have hslice_merge : (ptsTo a2 dqRem rem ∗ ptsTo (a2 + BitVec.ofNat 64 remLen) dqRem (slice.drop remLen)) =
        ptsTo a2 dqRem slice := (ptsTo_take_drop_eq a2 dqRem slice hrem_le (by omega)).symm
    have hlen128 : (blk0 ++ blk1).length = 128 := by rw [List.length_append, hblk_lens.1, hblk_lens.2.1]
    prog_steps_block
    by_cases h56 : remLen < 56
    · prog_branch_true
      rw [show sha256CompressState st (blk0.take 64) = haclUpdateLastState sha256CompressState totlen rem st by
        have hp := haclPadTail_length_lt56 totlen (by rw [hrem_len]; exact h56)
        rw [List.take_of_length_le (le_of_eq hblk_lens.1)]; dsimp only [blk0, pad, haclUpdateLastState]
        rw [hrem_len, List.take_of_length_le (le_of_eq hp)]; simp only [h56, ↓reduceIte]]
      prog_enter; prog_steps_block
      refine Entails.trans (by rw [← hmerge128, ← hslice_merge]; sep_perm :
        _ ⊢ ptsTo (ab 0) .full (blk0 ++ blk1) ∗ ptsTo a2 dqRem slice ∗
            ptsTo a4 .full (shaStateBytes (haclUpdateLastState sha256CompressState totlen rem st))) ?_
      prog_reclaim
    · prog_branch_false; prog_enter; prog_steps_block
      prog_ext_call! (Arm64EnvCtx.withCallFam_self _ _ _ _
        (ab 0 + 64#64, Dfrac.full, blk1, a4, sha256CompressState st (blk0.take 64))) => _
      · exact ⟨rfl, by rw [hblk_lens.2.1]; rfl, by omega, by bv_omega, rfl, hx5_ge8, hbnd_st⟩
      rw [show sha256CompressState (sha256CompressState st (blk0.take 64)) (blk1.take 64) =
          haclUpdateLastState sha256CompressState totlen rem st by
        rw [List.take_of_length_le (le_of_eq hblk_lens.1), List.take_of_length_le (le_of_eq hblk_lens.2.1)]
        dsimp only [blk0, blk1, pad, haclUpdateLastState]; rw [hrem_len]; simp only [h56, ↓reduceIte]]
      prog_steps_block
      refine Entails.trans (by rw [← hmerge128, ← hslice_merge]; sep_perm :
        _ ⊢ ptsTo (ab 0) .full (blk0 ++ blk1) ∗ ptsTo a2 dqRem slice ∗
            ptsTo a4 .full (shaStateBytes (haclUpdateLastState sha256CompressState totlen rem st))) ?_
      prog_reclaim

theorem hacl_sha256_update_last_in_runtime_ctx
    (hpl : HaclSha256Placement pl) (hrpl : RuntimePlacement pl)
    (hhacl : ctx ⊢ HaclSha256LoadedCtx pl) (hrctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr haclSha256UpdateLastSym) ctx
      (haclSha256UpdateLastSpec totlen remLen remA dqRem slice stA st) :=
  hacl_sha256_update_last_sym_ok totlen remLen remA dqRem slice stA st hpl hhacl
    (Entails.trans hrctx (by unfold RuntimeLoadedCtx; sep_cancel)) hrpl.sym_memcpy

end UpdateLastOk

/-! ## 2. `libcrux_sha2::hacl::hash_256` (`76` Instructions, ProofLib V5) -/

@[expose] def haclHash256UninitSpec (dstA msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) : AbiSpec where
  stackNeed := 480
  pre := fun rb =>
    ⌜rb.x0 = dstA ∧ 32 ≤ rb.x1.toNat ∧ dstA.toNat + 32 ≤ 2 ^ 64 ∧ rb.x2 = msgA ∧ rb.x3.toNat = msg.length ∧
      msg.length < 2 ^ 32 ∧ msgA.toNat + msg.length ≤ 2 ^ 64 ∧ rb.x4.truncate 32 = BitVec.ofNat 32 msg.length⌝ ∗
    ptsToUninit dstA 32 ∗ ptsTo msgA dqMsg msg
  post := fun _ _ => ptsTo dstA .full (sha256With sha256CompressState msg) ∗ ptsTo msgA dqMsg msg

@[expose] def haclHash256Spec (dstA : BitVec 64) (dst : List (BitVec 8))
    (msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) : AbiSpec where
  stackNeed := 480
  pre := fun rb =>
    ⌜rb.x0 = dstA ∧ 32 ≤ rb.x1.toNat ∧ 32 ≤ dst.length ∧ dstA.toNat + dst.length ≤ 2 ^ 64 ∧
      rb.x2 = msgA ∧ rb.x3.toNat = msg.length ∧ msg.length < 2 ^ 32 ∧ msgA.toNat + msg.length ≤ 2 ^ 64 ∧
      rb.x4.truncate 32 = BitVec.ofNat 32 msg.length⌝ ∗
    ptsTo dstA .full dst ∗ ptsTo msgA dqMsg msg
  post := fun _ _ => ptsTo dstA .full (sha256With sha256CompressState msg ++ dst.drop 32) ∗ ptsTo msgA dqMsg msg

#derive_abi_frames haclHash256Spec

private theorem sha2_cst16_iv_eq :
    leBytes128 (word128OfBytesLE libcrux_sha2_cst16_offe0Atom.bytes 0) ++
      leBytes128 (word128OfBytesLE libcrux_sha2_cst16_offf0Atom.bytes 0) = shaStateBytes sha256IV := by
  decide +kernel

private theorem arm64RawTable_1408 : arm64RawTable 1408 = some (.pureDet, .ditSafe, [.v128]) := by
  decide +kernel

private theorem arm64RawSimdEval_rev32_16b (v : BitVec 128) :
    arm64RawSimdEval 1408 [.v128 v] = some [.v128 (simdRev32_128 v)] := by
  have hw (w : BitVec 32) :
      (Id.run do
        let mut acc : BitVec 32 := 0#32
        let m32 : BitVec 64 := (1#64 <<< (8 <<< (0#2 : BitVec 2).toNat)) - 1#64
        for i in [0 : 32 / (8 <<< (0#2 : BitVec 2).toNat)] do
          let elem := (w >>> (i * (8 <<< (0#2 : BitVec 2).toNat))) &&& (m32.truncate 32)
          acc := acc ||| (elem <<< ((32 / (8 <<< (0#2 : BitVec 2).toNat) - 1 - i) * (8 <<< (0#2 : BitVec 2).toNat)))
        return acc) = simdRev32Word w := by
    change (bind (forIn [0:4] 0#32 fun i __s =>
      pure (ForInStep.yield (__s ||| ((w >>> (i * 8)) &&& 0xff#32) <<< ((4 - 1 - i) * 8))))
      (fun __s => (pure __s : Id (BitVec 32)))).run = _
    rw [show (forIn [0:4] : _ → _ → Id (BitVec 32)) = instForInOfForIn'.forIn [0:4] from rfl,
        Std.Legacy.Range.forIn_eq_forIn_range']
    change (bind (forIn [0, 1, 2, 3] 0#32 (fun i __s =>
      (pure (ForInStep.yield (__s ||| ((w >>> (i * 8)) &&& 0xff#32) <<< ((4 - 1 - i) * 8))) : Id _))) pure).run = _
    simp only [List.forIn_cons, List.forIn_nil, Id.run, bind, pure, Nat.zero_mul, Nat.reduceMul, Nat.reduceSub]
    rfl
  unfold arm64RawSimdEval
  simp only [show SimdRawKey.ofRawId? 1408 = some (.twoRegMisc true true 0#2 0#5) by decide +kernel,
    show simdTwoRegMiscValid true true 0#2 0#5 = true by decide +kernel,
    show simdTwoRegMiscReadsRd true 0#5 = false by decide +kernel, ↓reduceIte, Bool.false_eq_true]
  unfold evalSimdTwoRegMiscVal
  simp only [show (!true && 0#5 == 0#5 && 0#2 != 3#2) = false by decide +kernel,
    show (true && 0#5 == 0#5 && decide ((0#2 : BitVec 2).toNat < 2)) = true by decide +kernel,
    Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq, List.cons.injEq, Val.v128.injEq, and_true]
  rw [hw, hw, hw, hw]; rfl

private theorem and32_mask_c0 {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n &&& 0xffffffc0#32).zeroExtend 64 = BitVec.ofNat 64 (64 * (n / 64)) := by
  have hsh : ∀ w : BitVec 32, w &&& 0xffffffc0#32 = (w >>> 6) <<< 6 := fun w => by bv_solve
  rw [hsh]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow]; omega

private theorem and32_mask_3f {n : Nat} :
    BitVec.ofNat 32 n &&& 0x3f#32 = BitVec.ofNat 32 (n - 64 * (n / 64)) := by
  have hsh : ∀ w : BitVec 32, w &&& 0x3f#32 = (w <<< 26) >>> 26 := fun w => by bv_solve
  rw [hsh]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega

private theorem roData_sha2_cst16 {ctx : SepProp} {pl : LinkPlacement}
    (atom : AtomSep.ObjLink.ObjDataAtom) (hload : ctx ⊢ AtomSep.ObjLink.RODataAtomLoaded atom pl)
    (hrel : atom.relocs = [] := by rfl) (hsz : atom.bytes.length = atom.size := by decide +kernel)
    (heq : leBytes128 (word128OfBytesLE atom.bytes 0) = atom.bytes := by decide +kernel) :
    ctx ⊢ ptsTo (pl.atomAddr atom.id) .discarded (leBytes128 (word128OfBytesLE atom.bytes 0)) := by
  rw [heq]; exact Entails.trans hload (roDataAtomLoaded_noRelocs hrel hsz)

private def hash256LiveHints : Arm64AtomHints :=
  markDeadHints [0xe8, 0x100, 0x118] [2, 3] sha2HaclHash256_hints

private def hash256LiveL1 : V4Fn :=
  markDeadFn [0xe8, 0x100, 0x118] sha2HaclHash256_hints sha2HaclHash256_l1

private def hash256LiveL2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased hash256LiveL1 ProofLib.V4.L2.L2Hints.default

private theorem hash256Live_atom_ok :
    checkArm64Atom rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom
      sha2HaclHash256_ccTable hash256LiveHints hash256LiveL1 = true := by decide +kernel

private theorem hash256Live_noTls : fnUsesTlsBase hash256LiveL1 = false := by decide +kernel

private theorem hash256Live_venChk :
    liveCallRelocsIn rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom
      hash256LiveHints [0x74, 0xac] = true := by decide +kernel

private theorem hash256Live_callees_eq :
    hash256LiveHints.callees =
      [{ sym := 2, target := .atom rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtomId 0, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv },
       { sym := 3, target := .sym "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_last" false, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv }] := by
  decide +kernel

private theorem hash256Live_dataRefs_eq :
    hash256LiveHints.dataRefs =
      [{ sym := 0, target := .atom libcrux_sha2_cst16_offe0Atom.id 0, addend := 0, symAddend := 0 },
       { sym := 1, target := .atom libcrux_sha2_cst16_offf0Atom.id 0, addend := 0, symAddend := 0 }] := by
  decide +kernel

private def hash256SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr libcrux_sha2_cst16_offe0Atom.id
  | 1 => pl.atomAddr libcrux_sha2_cst16_offf0Atom.id
  | 2 => pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtomId
  | 3 => pl.symAddr haclSha256UpdateLastSym
  | 99 => pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.id
  | _ => 0#64

private def hash256StackOf : SymId → Nat | 2 => 160 | 3 => 352 | 99 => 480 | _ => 0

private def hash256Ext (pl : LinkPlacement) (totlen remLen : Nat) (remA : BitVec 64)
    (dqRem : Dfrac) (slice : List (BitVec 8)) (stMid : ShaState) : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty (hash256SymAddr pl) sha2HaclHash256_ccTable)
    |>.withCallFam 3 2 (fun stA : BitVec 64 =>
      mkV4GprSpec 2 6 0
        (updateLastPre totlen remLen remA dqRem slice stA stMid)
        (updateLastPost totlen remLen remA dqRem slice stA stMid)))
    |>.withCallFam 2 1 (sha256UpdateV4Spec 1)

private def hash256Prog : MidProg :=
  MidProg.empty.add 99
    { fn := hash256LiveL2, cc := 0, abPred := FrameChunksAbLayout hash256LiveHints.frameSize hash256LiveHints.chunks }

private def hash256UninitPre (dstA msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8)) :
    List (BitVec 64) → SepProp
  | [x0, x1, x2, x3, x4] =>
    ⌜x0 = dstA ∧ 32 ≤ x1.toNat ∧ dstA.toNat + 32 ≤ 2 ^ 64 ∧ x2 = msgA ∧ x3.toNat = msg.length ∧
      msg.length < 2 ^ 32 ∧ msgA.toNat + msg.length ≤ 2 ^ 64 ∧ x4.truncate 32 = BitVec.ofNat 32 msg.length⌝ ∗
    ptsToUninit dstA 32 ∗ ptsTo msgA dqMsg msg
  | _ => ⌜False⌝

private def hash256UninitPost (dstA msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (_ _ : List (BitVec 64)) : SepProp :=
  ptsTo dstA .full (sha256With sha256CompressState msg) ∗ ptsTo msgA dqMsg msg

private theorem hash256_v5_loop {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {dqMsg : Dfrac} {v19 v20 v21 v22 v23 : BitVec 64}
    {post tailPost : List Val → SepProp}
    (hupd : ∀ x, ext.calls 2 1 (sha256UpdateV4Spec 1 x))
    (hbnd_ab : (ab 0).toNat + 32 ≤ 2 ^ 64) (rem : Nat) :
    ∀ (R : SepProp) (curA curLen : BitVec 64) (curBs : List (BitVec 8)) (curSt : ShaState),
      rem + 1 < 2 ^ 32 → 64 * (rem + 1) ≤ curBs.length → curBs.length + 64 < 2 ^ 64 →
      curA.toNat + curBs.length ≤ 2 ^ 64 → curLen.toNat = curBs.length →
      ((R ∗ ptsTo curA dqMsg curBs ∗
        ptsTo (ab 0) .full (shaStateBytes ((chunks64 (curBs.take (64 * (rem + 1)))).foldl sha256CompressState curSt))) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased hash256Prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased ext { tlsBase := 0#64 } hash256LiveL2 ab post tailPost (fun o _ => onExit o) 4
          [.int .w64 v19, .int .w64 v20, .int .w64 v21, .int .w64 v22, .int .w64 v23]) →
      (R ∗ ptsTo curA dqMsg curBs ∗ ptsTo (ab 0) .full (shaStateBytes curSt)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased hash256Prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } hash256LiveL2 ab post tailPost (fun o _ => onExit o) 2
        [.int .w64 v19, .int .w64 v20, .int .w64 v21, .int .w64 v22, .int .w64 v23,
         .int .w64 (BitVec.ofNat 64 (rem + 1)), .int .w64 curA, .int .w64 curLen,
         .int .w64 (BitVec.ofNat 64 ((curBs.length + 64) / 64))] := by
  induction rem with
  | zero =>
    intro R curA curLen curBs curSt _ hbs_ge hbs_max hbnd_cur hlen hCont
    prog_enter; prog_steps_block; rw [pos_div64_beq_zero_false (by omega) hbs_max]; prog_branch_false
    prog_enter; prog_steps_block; prog_ext_call! (hupd (curA, dqMsg, curBs, ab 0, curSt)) => _; prog_steps_block
    rw [chunks64_exact_one (curBs.take 64) (List.length_take_of_le (by omega)), List.foldl_cons, List.foldl_nil] at hCont
    exact Entails.trans (by sep_perm) hCont
  | succ rem' ih =>
    intro R curA curLen curBs curSt hrem32 hbs_ge hbs_max hbnd_cur hlen hCont
    prog_enter; prog_steps_block; rw [pos_div64_beq_zero_false (by omega) hbs_max]; prog_branch_false
    prog_enter; prog_steps_block; prog_ext_call! (hupd (curA, dqMsg, curBs, ab 0, curSt)) => _
    · exact ⟨rfl, hlen, by omega, hbnd_cur, rfl, by decide, hbnd_ab⟩
    prog_steps_block; prog_branch_true
    rw [show BitVec.ofNat 64 (rem' + 1 + 1) - 1#64 = BitVec.ofNat 64 (rem' + 1) by bv_omega,
        show BitVec.ofNat 64 ((curBs.length + 64) / 64) - 1#64 =
          BitVec.ofNat 64 (((curBs.drop 64).length + 64) / 64) by
          rw [List.length_drop]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega]
    have hsplit := ptsTo_take_drop_eq curA dqMsg curBs (k := 64) (by omega) (by omega)
    refine Entails.trans (by rw [hsplit]; sep_perm :
      _ ⊢ (R ∗ ptsTo curA dqMsg (curBs.take 64)) ∗ ptsTo (curA + 64#64) dqMsg (curBs.drop 64) ∗
          ptsTo (ab 0) .full (shaStateBytes (sha256CompressState curSt (curBs.take 64)))) ?_
    refine ih (R ∗ ptsTo curA dqMsg (curBs.take 64)) (curA + 64#64) (curLen - 64#64)
      (curBs.drop 64) (sha256CompressState curSt (curBs.take 64))
      (by omega) (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
      (by rw [List.length_drop]; bv_omega) (by rw [List.length_drop]; bv_omega) ?_
    rw [chunks64_take_succ_blocks curBs (rem' + 1) hbs_ge, List.foldl_cons] at hCont
    exact Entails.trans (by rw [hsplit]; sep_perm) hCont

section Hash256Ok
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

theorem hacl_hash_256_uninit_sym_ok (dstA msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (hpl : HaclSha256Placement pl) (hhacl : ctx ⊢ HaclSha256LoadedCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr haclHash256Sym) ctx (haclHash256UninitSpec dstA msgA dqMsg msg) := by
  rw [hpl.sym_hash_256]
  have hcode_h : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom pl :=
    Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hcode_upd : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl :=
    Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
  have hro_e0 := roData_sha2_cst16 libcrux_sha2_cst16_offe0Atom
    (Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel))
  have hro_f0 := roData_sha2_cst16 libcrux_sha2_cst16_offf0Atom
    (Entails.trans hhacl (by unfold HaclSha256LoadedCtx; sep_cancel))
  have hven_h := atomLiveVeneers_of_offsets (ctx := ctx) (pl := pl) _ _ [0x74, 0xac]
    hash256Live_venChk (fun off hoff => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl
      · exact hpl.ven_hash256_update
      · exact hpl.ven_hash256_last)
  let nbytes := 64 * (msg.length / 64)
  let remLen := msg.length - nbytes
  let st_mid := (chunks64 (msg.take nbytes)).foldl sha256CompressState sha256IV
  let ext := hash256Ext pl msg.length remLen (msgA + BitVec.ofNat 64 nbytes) dqMsg (msg.drop nbytes) st_mid
  have hExtSound : Arm64ExtSound onExit ctx ext hash256StackOf .sysv := by
    dsimp only [ext, hash256Ext, sha256UpdateV4Spec]
    refine arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun ⟨blkA, dqBlk, bs, stA', st'⟩ => haclSha256UpdateSpec blkA dqBlk bs stA' st')
      (arm64ExtSound_withCallFam_abiCallOk_gpr
        (abiSpec := fun stA' : BitVec 64 =>
          haclSha256UpdateLastSpec msg.length remLen (msgA + BitVec.ofNat 64 nbytes) dqMsg (msg.drop nbytes) stA' st_mid)
        (arm64ExtSound_empty (hash256SymAddr pl) sha2HaclHash256_ccTable hash256StackOf)
        (by change sha2HaclHash256_ccTable.lookup 2 = _; decide +kernel) (fun _ => Nat.le_refl _)
        (fun stA' rb => by dsimp only [updateLastPre, aapcs64GprVals, haclSha256UpdateLastSpec]; exact Entails.rfl)
        (fun stA' rb rb' => by dsimp only [updateLastPost, aapcs64GprVals, haclSha256UpdateLastSpec]; exact Entails.rfl)
        (fun stA' => hacl_sha256_update_last_sym_ok msg.length remLen (msgA + BitVec.ofNat 64 nbytes)
          dqMsg (msg.drop nbytes) stA' st_mid hpl hhacl hmemcpy_code hsym_memcpy))
      (by change sha2HaclHash256_ccTable.lookup 1 = _; decide +kernel) (fun _ => Nat.le_refl _)
      (fun ⟨blkA, dqBlk, bs, stA', st'⟩ rb => by
        dsimp only [sha256UpdatePre, aapcs64GprVals, haclSha256UpdateSpec]; exact Entails.rfl)
      (fun ⟨blkA, dqBlk, bs, stA', st'⟩ rb rb' => by
        dsimp only [sha256UpdatePost, aapcs64GprVals, haclSha256UpdateSpec]; exact Entails.rfl)
      (fun ⟨blkA, dqBlk, bs, stA', st'⟩ => hacl_sha256_update_atom_ok blkA dqBlk bs stA' st' hcode_upd)
  have hLinked : Arm64ProgLinked onExit ctx hash256Prog ext hash256StackOf .sysv :=
    linkSingleLiveFn (entrySym := 99) (maxCalleeStack := 352)
      (l1 := hash256LiveL1) (l2 := hash256LiveL2) (hints := hash256LiveHints)
      hExtSound rfl rfl rfl rfl (by change sha2HaclHash256_ccTable.lookup 0 = _; decide +kernel) rfl (fun _ h => h)
      hash256Live_noTls hcode_h hven_h hash256Live_atom_ok
      (fun d hd => by rw [hash256Live_callees_eq] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
                      rcases hd with rfl | rfl <;> decide +kernel)
      (fun d hd => by rw [hash256Live_callees_eq] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
                      rcases hd with rfl | rfl <;>
                        simp [ext, hash256Ext, Arm64EnvCtx.empty, hash256SymAddr, haclSha256UpdateLastSym,
                              AtomSep.ObjLink.LinkPlacement.resolveTarget,
                              AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget])
      (hDataRefs := fun d hd => by
        rw [hash256Live_dataRefs_eq] at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;>
          simp [ext, hash256Ext, Arm64EnvCtx.empty, hash256SymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget])
  change AbiCallOk onExit (ext.symAddr 99) ctx _
  refine abiCallOk_of_wpProgCall_gpr hLinked (sym := 99) (ccId := 0) (nArgs := 5) (nRets := 0) (tp := 0#64)
    (by change sha2HaclHash256_ccTable.lookup 0 = _; decide +kernel) (Nat.le_refl _)
    (hash256UninitPre dstA msgA dqMsg msg) (hash256UninitPost dstA msgA dqMsg msg)
    (fun rb => by dsimp only [haclHash256UninitSpec, hash256UninitPre, aapcs64GprVals]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [haclHash256UninitSpec, hash256UninitPost, aapcs64GprVals]; exact Entails.rfl)
    (fun xs hlen => ?_)
  match xs with
  | [a0, a1, a2, a3, a4] =>
    dsimp only [hash256UninitPre, hash256UninitPost, List.map]
    prog_inline; intro ab _
    prog_alloca_split (ab 0) into [16, 16]
    refine entails_elim_pre fun hp hbnd_ab => ?_
    rcases hp with ⟨hx0_dst, hx1_ge32, hbnd_dst, hx2_msg, hx3_len, hmsg32, hbnd_msg, hx4_w⟩
    subst hx0_dst hx2_msg; dsimp only [AllocaSlot.size] at hbnd_ab
    have hro : ctx ⊢ ctx ∗
        ptsTo (pl.atomAddr libcrux_sha2_cst16_offe0Atom.id) .discarded (leBytes128 (word128OfBytesLE libcrux_sha2_cst16_offe0Atom.bytes 0)) ∗
        ptsTo (pl.atomAddr libcrux_sha2_cst16_offf0Atom.id) .discarded (leBytes128 (word128OfBytesLE libcrux_sha2_cst16_offf0Atom.bytes 0)) :=
      Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
        (AtomSep.sepConj_mono_right _ (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono hro_e0 hro_f0)))
    refine Entails.trans (AtomSep.sepConj_mono_left _ hro) ?_
    prog_enter; prog_steps_block
    have hst_iv :
        (ptsTo (ab 0) .full (Val.encodeLE MemW.w128 (Val.v128 (word128OfBytesLE libcrux_sha2_cst16_offe0Atom.bytes 0))) ∗
         ptsTo (ab 0 + 16#64) .full (Val.encodeLE MemW.w128 (Val.v128 (word128OfBytesLE libcrux_sha2_cst16_offf0Atom.bytes 0)))) =
        ptsTo (ab 0) .full (shaStateBytes sha256IV) := by
      change (ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE libcrux_sha2_cst16_offe0Atom.bytes 0)) ∗
              ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE libcrux_sha2_cst16_offf0Atom.bytes 0))) = _
      rw [← sha2_cst16_iv_eq, ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length]
    refine Entails.trans (by rw [← hst_iv]; sep_cancel :
      _ ⊢ ptsToUninit a0 32 ∗ ptsTo a2 dqMsg msg ∗ ptsTo (ab 0) .full (shaStateBytes sha256IV)) ?_
    have hmsg_max : msg.length + 64 < 2 ^ 64 := by omega
    have hjoin :
        (ptsToUninit a0 32 ∗ ptsTo a2 dqMsg msg ∗ ptsTo (ab 0) .full (shaStateBytes st_mid)) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased hash256Prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased ext { tlsBase := 0#64 } hash256LiveL2 ab
          (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep hash256LiveL2.allocas ab ∗
            matchGprList 0 rets (hash256UninitPost a0 a2 dqMsg msg [a0, a1, a2, a3, a4])))
          (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep hash256LiveL2.allocas ab ∗
            matchGprList 0 rets (hash256UninitPost a0 a2 dqMsg msg [a0, a1, a2, a3, a4])))
          (fun o _ => onExit o) 4
          [.int .w64 a1, .int .w64 a0, .int .w64 ((a4.truncate 32).zeroExtend 64), .int .w64 a2, .int .w64 a3] := by
      have hnbytes_le : nbytes ≤ msg.length := Nat.mul_div_le msg.length 64
      have hrem64 : remLen ≤ 64 := by have := Nat.lt_div_mul_add (a := msg.length) (b := 64) (by decide); omega
      have hx0_arg : (a4.truncate 32).zeroExtend 64 = BitVec.ofNat 64 msg.length := by
        rw [hx4_w]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_ofNat]; omega
      prog_enter; prog_steps_block
      rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 a4 &&& 4294967232#32) = BitVec.ofNat 64 nbytes by
        rw [hx4_w]; exact and32_mask_c0 hmsg32]
      prog_branch_false
      have hmsg_split := ptsTo_take_drop_eq a2 dqMsg msg hnbytes_le (by omega)
      refine Entails.trans (by rw [hmsg_split]; sep_perm :
        _ ⊢ ptsToUninit a0 32 ∗ ptsTo a2 dqMsg (msg.take nbytes) ∗
            ptsTo (a2 + BitVec.ofNat 64 nbytes) dqMsg (msg.drop nbytes) ∗ ptsTo (ab 0) .full (shaStateBytes st_mid)) ?_
      prog_enter; prog_steps_block
      have hlast : ext.calls 3 2 (mkV4GprSpec 2 6 0
          (updateLastPre msg.length remLen (a2 + BitVec.ofNat 64 nbytes) dqMsg (msg.drop nbytes) (ab 0) st_mid)
          (updateLastPost msg.length remLen (a2 + BitVec.ofNat 64 nbytes) dqMsg (msg.drop nbytes) (ab 0) st_mid)) :=
        Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ (ab 0))
      prog_ext_call! hlast => _
      · refine ⟨by simp only [BitVec.truncate, BitVec.zeroExtend]
                   change ((a4.truncate 32).zeroExtend 64).toNat = msg.length
                   rw [hx0_arg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
                hrem64, by simp only [BitVec.truncate, BitVec.zeroExtend, setWidth32_64]
                           change (a4.truncate 32 &&& 0x3f#32) = BitVec.ofNat 32 remLen; rw [hx4_w]; exact and32_mask_3f,
                rfl, by rw [List.length_drop]; bv_omega, by rw [List.length_drop],
                by rw [List.length_drop]; bv_omega, rfl, by decide, hbnd_ab⟩
      rw [List.take_of_length_le (by rw [List.length_drop] : (msg.drop nbytes).length ≤ remLen)]
      let st_last := haclUpdateLastState sha256CompressState msg.length (msg.drop nbytes) st_mid
      prog_steps_block; prog_branch_false
      have hst_chunks : ptsTo (ab 0) .full (shaStateBytes st_last) =
          (ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE (shaStateBytes st_last) 0)) ∗
           ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE (shaStateBytes st_last) 16))) := by
        conv_lhs => rw [bytes32_chunks2 (shaStateBytes st_last) (length_shaStateBytes st_last)]
        rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length]
      have hdst_split : ptsToUninit a0 32 = (ptsToUninit a0 16 ∗ ptsToUninit (a0 + 16#64) 16) := by
        simpa using (ProofLib.Core.V5.ptsToUninit_split_at (L := AtomSep.IPM.instIpmLogicAtomSep) a0 16 16 (by decide))
      refine Entails.trans (by rw [hst_chunks, hdst_split]; sep_perm :
        _ ⊢ ptsToUninit a0 16 ∗ ptsToUninit (a0 + 16#64) 16 ∗
            ptsTo a2 dqMsg (msg.take nbytes) ∗ ptsTo (a2 + BitVec.ofNat 64 nbytes) dqMsg (msg.drop nbytes) ∗
            ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE (shaStateBytes st_last) 0)) ∗
            ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE (shaStateBytes st_last) 16))) ?_
      prog_enter; prog_steps_block
      have hdst_eq :
          (ptsTo a0 .full (leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes st_last) 0))) ∗
           ptsTo (a0 + 16#64) .full (leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes st_last) 16)))) =
          ptsTo a0 .full (sha256With sha256CompressState msg) := by
        rw [← haclHash256Pure_eq_sha256With sha256CompressState msg, ← shaStateBytes_rev32_pair_eq st_last,
            ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length]
      have hlen32 : (shaStateBytes st_last).length = 32 := length_shaStateBytes st_last
      refine wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) arm64RawTable_1408 rfl (arm64RawSimdEval_rev32_16b _) ?_
      refine wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) arm64RawTable_1408 rfl (arm64RawSimdEval_rev32_16b _) ?_
      prog_steps_block
      refine Entails.trans (by
        simp only [show ∀ v, Val.encodeLE MemW.w128 (Val.v128 v) = leBytes128 v from fun _ => rfl]
        rw [← hdst_eq, ← hst_chunks, hmsg_split]; sep_perm :
        _ ⊢ ptsTo (ab 0) .full (shaStateBytes st_last) ∗
            ptsTo a0 .full (sha256With sha256CompressState msg) ∗ ptsTo a2 dqMsg msg) ?_
      prog_reclaim
    cases hcbz : (BitVec.truncate 32 a4 >>> 6 == 0#32)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hge64 : 64 ≤ msg.length := by
        by_contra hlt; have hz := lsr6_zext32_of_lt32 hmsg32 hx4_w; rw [Nat.div_eq_of_lt (by omega)] at hz
        have heq : BitVec.truncate 32 a4 >>> 6 = 0#32 :=
          (setWidth32_64 _).symm.trans (congrArg (BitVec.setWidth 32) hz)
        rw [beq_iff_eq.mpr heq] at hcbz; cases hcbz
      prog_enter; prog_steps_block
      rw [add64_lsr6_eq hx3_len hmsg_max, lsr6_zext32_of_lt32 hmsg32 hx4_w,
          show msg.length / 64 = (msg.length / 64 - 1) + 1 by omega]
      refine hash256_v5_loop (dqMsg := dqMsg)
        (fun x => Arm64EnvCtx.withCallFam_self _ _ _ _ x) hbnd_ab (msg.length / 64 - 1)
        (ptsToUninit a0 32) a2 a3 msg sha256IV
        (by omega) (by have := Nat.mul_div_le msg.length 64; omega) hmsg_max hbnd_msg hx3_len ?_
      rw [show (chunks64 (msg.take (64 * (msg.length / 64 - 1 + 1)))).foldl sha256CompressState sha256IV = st_mid by
        dsimp only [st_mid, nbytes]; rw [show msg.length / 64 - 1 + 1 = msg.length / 64 by omega]]
      exact hjoin
    · simp only [↓reduceIte]
      have hdiv0 : msg.length / 64 = 0 := by
        have hz := lsr6_zext32_of_lt32 hmsg32 hx4_w; rw [beq_iff_eq.mp hcbz] at hz
        have htn := congrArg BitVec.toNat hz; simp only [BitVec.setWidth_zero, BitVec.toNat_ofNat] at htn; omega
      rw [show sha256IV = st_mid by
        dsimp only [st_mid, nbytes]; rw [hdiv0, Nat.mul_zero, List.take_zero,
          chunks64_of_length_lt (by decide), List.foldl_nil]]
      exact hjoin

theorem hacl_hash_256_sym_ok (dstA : BitVec 64) (dst : List (BitVec 8))
    (msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (hpl : HaclSha256Placement pl) (hhacl : ctx ⊢ HaclSha256LoadedCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr haclHash256Sym) ctx (haclHash256Spec dstA dst msgA dqMsg msg) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp; dsimp only [haclHash256Spec]
  refine (fun {A B C R : SepProp} {P : Prop} {pc post} (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) =>
      Reaches.mono_pre (P := A ∗ B ∗ C ∗ ⌜P⌝ ∗ R) (by sep_perm) (Reaches.pure_left hk))
    fun ⟨hx0, hx1_ge32, hdst32, hbnd_dst, hx2, hx3, hmsg32, hbnd_msg, hx4_w⟩ => ?_
  sep_rw [ptsTo_take_drop_eq dstA .full dst hdst32 (by omega), ptsTo_uninit_of_full dstA (dst.take 32)]
  rw [List.length_take_of_le hdst32]
  have hok := Reaches.frame (ptsTo (dstA + 32#64) .full (dst.drop 32))
    ((hacl_hash_256_uninit_sym_ok (onExit := onExit) dstA msgA dqMsg msg hpl hhacl hmemcpy_code hsym_memcpy)
      rb0 480 hsp (Nat.le_refl 480))
  dsimp only [haclHash256UninitSpec] at hok
  have hp : rb0.x0 = dstA ∧ 32 ≤ rb0.x1.toNat ∧ dstA.toNat + 32 ≤ 2 ^ 64 ∧
      rb0.x2 = msgA ∧ rb0.x3.toNat = msg.length ∧ msg.length < 2 ^ 32 ∧
      msgA.toNat + msg.length ≤ 2 ^ 64 ∧ rb0.x4.truncate 32 = BitVec.ofNat 32 msg.length :=
    ⟨hx0, hx1_ge32, by omega, hx2, hx3, hmsg32, hbnd_msg, hx4_w⟩
  refine Reaches.mono_post (fun pc' => ?_)
    (Reaches.mono_pre (Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)) hok)
  rw [ptsTo_append (by rw [sha256With_length, List.length_drop]; omega),
      sha256With_length, sepConj_assoc, sepExists_sepConj_left]
  exact sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans (by sep_perm) (sepExists_intro _ rb'))

theorem hacl_hash_256_atom_ok (dstA : BitVec 64) (dst : List (BitVec 8))
    (msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (hpl : HaclSha256Placement pl) (hhacl : ctx ⊢ HaclSha256LoadedCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.id)
      ctx (haclHash256Spec dstA dst msgA dqMsg msg) := by
  rw [← hpl.sym_hash_256]
  exact hacl_hash_256_sym_ok dstA dst msgA dqMsg msg hpl hhacl hmemcpy_code hsym_memcpy

theorem hacl_hash_256_in_runtime_ctx (dstA : BitVec 64) (dst : List (BitVec 8))
    (msgA : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
    (hpl : HaclSha256Placement pl) (hrpl : RuntimePlacement pl)
    (hhacl : ctx ⊢ HaclSha256LoadedCtx pl) (hrctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr haclHash256Sym) ctx (haclHash256Spec dstA dst msgA dqMsg msg) :=
  hacl_hash_256_sym_ok dstA dst msgA dqMsg msg hpl hhacl
    (Entails.trans hrctx (by unfold RuntimeLoadedCtx; sep_cancel)) hrpl.sym_memcpy

end Hash256Ok

end LibsignalBinary.Proofs.Crypto.Sha2.HaclApi
