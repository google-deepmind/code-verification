/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Generic Sub-Message / Bytes Loop-Budget & Flex Niche-Init Helpers (`AutoArm64W1S3FlexInit`)

Shared parametric helpers for unified `.linear`/`.canon` sub-message calls (`sub_msg_need_le_u`,
`sub_msg_ok_loopU`), `bytes::merge` field steps (`bytes_step_budget_u`, `bytes_step_ok_loopU`),
and `Option<SubMsg>` flex niche-initialization lemmas across `ProtoMergeUnchunked*`,
`ProtoMergeChunked*`, `ProtoMergeV1*`, and `ProtoDecodeState*`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Dfrac Entails emp ptsTo ptsToU64 ptsToUninit
  pure_sepConj_intro_left sepConj_assoc sepConj_mono
  ptsTo_append length_leBytes64 writeSlice_zero_exact)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr
  decodeVarint decodeKey mergeBytes mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep mergeLoopBin)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeMessage_suffix mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (LoopBudget mergeLoopBin_limit_le_of_some
  loopBudget_step_err)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU loopBudgetU_has_step_lin
  loopU_step_canon_info loopU_ok_of_field
  MaybeZeroCapByteVecOwn maybeZeroCapByteVec_of_words
  MaybeExactNestedByteVecOwn exactNestedByteVec_of_empty_hdr exactNestedByteVec_to_spqr
  AuthFlexOwn bytesMergeCanonPhys bytesMergeCanonSlots
  bytesCostP bytesCostS SpqrProtoCodecDepsU)

/-! ## 1. Generic Sub-Message Budget & Loop-Continuation Combinators -/

private theorem sub_msg_need_le_lin {M SubM : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {subMf : SubM → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (SubM × List (BitVec 8))}
    {C E k_sub k_par pa curAvail limit depth depth' : Nat}
    {m0 curM : M} {subInit : SubM} {bs0 cur rest : List (BitVec 8)}
    {tag : BitVec 32} {wt_f : WireType}
    (hk : k_sub ≤ k_par) (hgt : limit < cur.length) (hlt_dv : rest.length < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (herr_imp : ∀ e, mergeMessage subMf wt_f subInit rest depth' = .error e →
      mf curM tag wt_f rest depth' = .error e)
    (hok_imp : ∀ s' rest', mergeMessage subMf wt_f subInit rest depth' = .ok (s', rest') →
      ∃ nextM, mf curM tag wt_f rest depth' = .ok (nextM, rest'))
    (hb : LoopBudget mf C E k_par pa m0 bs0 depth curM cur limit depth' curAvail) :
    mergePhysNeed subMf C E k_sub wt_f subInit rest depth' ≤ curAvail := by
  unfold mergePhysNeed
  rcases hsub : mergeMessage subMf wt_f subInit rest depth' with esub | ⟨s', rest'⟩
  · dsimp only
    have hstep := loopBudget_step_err hgt hdk (herr_imp esub hsub) hb
    have hmul : (k_sub + 1) * E ≤ (k_par + 1) * E := Nat.mul_le_mul_right E (by omega)
    omega
  · dsimp only
    obtain ⟨nextM, hmf_ok⟩ := hok_imp s' rest' hsub
    obtain ⟨_, _⟩ := mergeMessage_suffix hsub
    unfold LoopBudget at hb
    have hle_not : ¬ (cur.length ≤ limit) := by omega
    obtain ⟨fuel', hfuel_eq⟩ : ∃ fuel', cur.length - limit = fuel' + 1 := ⟨cur.length - limit - 1, by omega⟩
    have hbin : mergeLoopBin mf (cur.length - limit) curM cur limit depth' =
        mergeLoopBin mf fuel' nextM rest' limit depth' := by
      rw [hfuel_eq]
      conv => lhs; unfold mergeLoopBin
      simp only [hle_not, ↓reduceIte, hdk, Except.toOption, hmf_ok]
    rw [hbin] at hb
    rcases hrem : mergeLoopBin mf fuel' nextM rest' limit depth' with _ | mFinal
    · rw [hrem] at hb; dsimp only at hb
      have := Nat.mul_le_mul_left C (show rest.length - rest'.length ≤ cur.length by omega); omega
    · rw [hrem] at hb; dsimp only at hb
      have hlim_le := mergeLoopBin_limit_le_of_some hrem
      have := Nat.mul_le_mul_left C (show rest.length - rest'.length ≤ cur.length - limit by omega); omega

/-- Derives sub-message phys/slots budget bounds and `.canon` well-formedness from a parent
`LoopBudgetU` for any child message call with `k_sub ≤ k_par`. -/
theorem sub_msg_need_le_u {M F SubM SubF : Type} {mode : BudgetMode}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {subMf : SubM → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (SubM × List (BitVec 8))}
    {subSc : SubF → SubM → BitVec 32 → WireType → List (BitVec 8) → Option (SubF × Nat × Nat)}
    {Cp Ep Cs Es k_sub k_par pa sa curP curS limit depth depth' : Nat}
    {f0 curF nextF : F} {m0 curM : M} {subF0 : SubF} {subInit : SubM}
    {bs0 cur rest : List (BitVec 8)} {tag : BitVec 32} {wt_f : WireType}
    (hk : k_sub ≤ k_par) (hgt : limit < cur.length) (hlt_dv : rest.length < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (herr_imp : ∀ e, mergeMessage subMf wt_f subInit rest depth' = .error e →
      mf curM tag wt_f rest depth' = .error e)
    (hok_imp : ∀ s' rest', mergeMessage subMf wt_f subInit rest depth' = .ok (s', rest') →
      ∃ nextM, mf curM tag wt_f rest depth' = .ok (nextM, rest'))
    (hcan_sc : mode = .canon → ∀ f' p s, sc curF curM tag wt_f rest = some (f', p, s) →
      f' = nextF ∧ ∃ rf, mergeMsgCanon subMf subSc wt_f subF0 subInit rest depth' = some (rf, p, s))
    (hb : LoopBudgetU mode mf sc Cp Ep Cs Es k_par pa sa f0 m0 bs0 depth curF curM cur limit depth' curP curS) :
    msgPhysNeedU mode subMf subSc Cp Ep k_sub wt_f subF0 subInit rest depth' ≤ curP ∧
    msgSlotsNeedU mode subMf subSc Cs Es k_sub wt_f subF0 subInit rest depth' ≤ curS ∧
    (mode = .canon → (mergeMsgCanon subMf subSc wt_f subF0 subInit rest depth').isSome = true) ∧
    (mode = .canon → sc curF curM tag wt_f rest =
      some (nextF,
        msgPhysNeedU mode subMf subSc Cp Ep k_sub wt_f subF0 subInit rest depth',
        msgSlotsNeedU mode subMf subSc Cs Es k_sub wt_f subF0 subInit rest depth')) := by
  cases mode with
  | linear =>
    obtain ⟨hbp, hbs⟩ := hb
    exact ⟨sub_msg_need_le_lin hk hgt hlt_dv hdk herr_imp hok_imp hbp,
      sub_msg_need_le_lin hk hgt hlt_dv hdk herr_imp hok_imp hbs,
      (fun h => nomatch h), (fun h => nomatch h)⟩
  | canon =>
    obtain ⟨f', cp, cs, _, _, hsc, _, hcp, hcs⟩ := loopU_step_canon_info hgt hdk hb
    obtain ⟨rfl, rf, hmc⟩ := hcan_sc rfl f' cp cs hsc
    dsimp only [msgPhysNeedU, msgSlotsNeedU]
    rw [hmc]
    exact ⟨hcp, hcs, fun _ => rfl, fun _ => hsc⟩

/-- Advances `mergeLoopBin` and `LoopBudgetU` after a successful unified sub-message call. -/
theorem sub_msg_ok_loopU {M F SubM SubF : Type} {mode : BudgetMode}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {subMf : SubM → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (SubM × List (BitVec 8))}
    {subSc : SubF → SubM → BitVec 32 → WireType → List (BitVec 8) → Option (SubF × Nat × Nat)}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {Cp Ep Cs Es k_sub k_par pa sa curP curS pa' sa' depth depth' : Nat}
    {f0 curF nextF : F} {m0 curM nextM : M} {subF0 : SubF} {subInit s' : SubM}
    {bs0 rest0 cur rest rest' : List (BitVec 8)} {len : BitVec 64} {tag : BitVec 32} {wt_f : WireType}
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hsub : mergeMessage subMf wt_f subInit rest depth' = .ok (s', rest'))
    (hmf_ok : mf curM tag wt_f rest depth' = .ok (nextM, rest'))
    (hcan_eq : mode = .canon → sc curF curM tag wt_f rest =
      some (nextF,
        msgPhysNeedU mode subMf subSc Cp Ep k_sub wt_f subF0 subInit rest depth',
        msgSlotsNeedU mode subMf subSc Cs Es k_sub wt_f subF0 subInit rest depth'))
    (hpa_sub : curP - msgPhysNeedU mode subMf subSc Cp Ep k_sub wt_f subF0 subInit rest depth' ≤ pa')
    (hsa_sub : curS - msgSlotsNeedU mode subMf subSc Cs Es k_sub wt_f subF0 subInit rest depth' ≤ sa')
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth')
    (hb : LoopBudgetU mode mf sc Cp Ep Cs Es k_par pa sa f0 m0 bs0 depth curF curM cur (rest0.length - len.toNat) depth' curP curS)
    (hd : depth = depth' + 1 := by rfl) :
    mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (rest'.length - (rest0.length - len.toNat)) nextM rest' (rest0.length - len.toNat) depth' ∧
    LoopBudgetU mode mf sc Cp Ep Cs Es k_par pa sa f0 m0 bs0 depth nextF nextM rest' (rest0.length - len.toNat) depth' pa' sa' := by
  have ⟨_, _⟩ := mergeMessage_suffix hsub
  exact loopU_ok_of_field hmf hgt hdk hmf_ok
    (costP := msgPhysNeedU mode subMf subSc Cp Ep k_sub wt_f subF0 subInit rest depth')
    (costS := msgSlotsNeedU mode subMf subSc Cs Es k_sub wt_f subF0 subInit rest depth')
    (nextF := nextF) (nextPhys := pa') (nextSlots := sa')
    (fun hlin => by
      subst hlin
      dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed]
      rw [hsub]; dsimp only
      exact ⟨Nat.mul_le_mul_left Cp (by omega), Nat.mul_le_mul_left Cs (by omega)⟩)
    hcan_eq hpa_sub hsa_sub hloop_eq hb hd

/-! ## 2. Generic `bytes::merge` Field-Step Combinators -/

/-- Extracts phys/slots bounds and `.canon` precondition for any single `bytes::merge` field tag. -/
theorem bytes_step_budget_u {M F : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {k pa sa curP curS limit depth depth' : Nat} {f0 curF nextF : F} {m0 curM : M}
    {bs0 cur rest : List (BitVec 8)} {tag : BitVec 32} {wt_f : WireType}
    (frBit : Bool)
    (hgt : limit < cur.length) (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hsc_eq : sc curF curM tag wt_f rest =
      if frBit && (mergeBytes wt_f rest).toOption.isSome then
        some (nextF, bytesMergeCanonPhys wt_f rest, bytesMergeCanonSlots wt_f rest)
      else none)
    (hb : LoopBudgetU mode mf sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots k pa sa
      f0 m0 bs0 depth curF curM cur limit depth' curP curS) :
    bytesCostP mode deps.bytesPhys wt_f rest ≤ curP ∧
    bytesCostS mode deps.bytesSlots wt_f rest ≤ curS ∧
    (mode = .canon → frBit = true ∧ ∃ newBs cur', mergeBytes wt_f rest = .ok (newBs, cur')) ∧
    (mode = .canon → sc curF curM tag wt_f rest =
      some (nextF, bytesCostP mode deps.bytesPhys wt_f rest, bytesCostS mode deps.bytesSlots wt_f rest)) := by
  cases mode with
  | linear =>
    have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
    have hsp := deps.stepPhys_bounds; have hss := deps.stepSlots_bounds
    dsimp only [bytesCostP, bytesCostS]
    exact ⟨by omega, by omega, (fun h => nomatch h), (fun h => nomatch h)⟩
  | canon =>
    obtain ⟨f', cp, cs, _, _, hsc, _, hcp, hcs⟩ := loopU_step_canon_info hgt hdk hb
    rw [hsc_eq] at hsc
    cases hfr : frBit with
    | false => simp [hfr] at hsc
    | true =>
      rcases hmb : mergeBytes wt_f rest with _ | ⟨newBs, cur'⟩
      · simp [hfr, hmb, Except.toOption] at hsc
      · simp only [hfr, hmb, Except.toOption, Option.isSome_some, Bool.and_self, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hsc
        rcases hsc with ⟨rfl, rfl, rfl⟩
        exact ⟨hcp, hcs, fun _ => ⟨rfl, newBs, cur', rfl⟩, fun _ => by
          rw [hsc_eq]; simp [hfr, hmb, Except.toOption, bytesCostP, bytesCostS]⟩

/-- Advances `mergeLoopBin` and `LoopBudgetU` after a successful unified `bytes::merge` call. -/
theorem bytes_step_ok_loopU {M F : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {k pa sa curP curS pa' sa' depth depth' : Nat} {f0 curF nextF : F} {m0 curM nextM : M}
    {bs0 rest0 cur rest rest' : List (BitVec 8)} {len : BitVec 64} {tag : BitVec 32} {wt_f : WireType}
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hlt_mb : rest'.length ≤ rest.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hmf_ok : mf curM tag wt_f rest depth' = .ok (nextM, rest'))
    (hcan_eq : mode = .canon → sc curF curM tag wt_f rest =
      some (nextF, bytesCostP mode deps.bytesPhys wt_f rest, bytesCostS mode deps.bytesSlots wt_f rest))
    (hpa_sub : curP - bytesCostP mode deps.bytesPhys wt_f rest ≤ pa')
    (hsa_sub : curS - bytesCostS mode deps.bytesSlots wt_f rest ≤ sa')
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth')
    (hb : LoopBudgetU mode mf sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots k pa sa
      f0 m0 bs0 depth curF curM cur (rest0.length - len.toNat) depth' curP curS)
    (hd : depth = depth' + 1 := by rfl) :
    mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (rest'.length - (rest0.length - len.toNat)) nextM rest' (rest0.length - len.toNat) depth' ∧
    LoopBudgetU mode mf sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots k pa sa
      f0 m0 bs0 depth nextF nextM rest' (rest0.length - len.toNat) depth' pa' sa' :=
  loopU_ok_of_field hmf hgt hdk hmf_ok
    (costP := bytesCostP mode deps.bytesPhys wt_f rest)
    (costS := bytesCostS mode deps.bytesSlots wt_f rest)
    (nextF := nextF) (nextPhys := pa') (nextSlots := sa')
    (fun hlin => by
      subst hlin
      have hsp := deps.stepPhys_bounds; have hss := deps.stepSlots_bounds
      have h1 := Nat.mul_le_mul_left deps.stepPhys (show 1 ≤ cur.length - rest'.length by omega)
      have h2 := Nat.mul_le_mul_left deps.stepSlots (show 1 ≤ cur.length - rest'.length by omega)
      dsimp only [bytesCostP, bytesCostS]; omega)
    hcan_eq hpa_sub hsa_sub hloop_eq hb hd

/-! ## 3. Flex Ownership Default-Initialization Lemmas -/

theorem maybeExactNestedByteVec_of_empty_hdr (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (hb : hdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hnz : bufPtr ≠ 0#64) (hal8 : bufPtr.toNat % 8 = 0) :
    (ptsToU64 hdrPtr .full 0#64 ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full 0#64) ⊢ MaybeExactNestedByteVecOwn exact block hdrPtr [] := by
  cases exact with
  | false =>
    exact Entails.trans (exactNestedByteVec_of_empty_hdr block hdrPtr bufPtr hb hnz hal8)
      (exactNestedByteVec_to_spqr block hdrPtr [])
  | true => exact exactNestedByteVec_of_empty_hdr block hdrPtr bufPtr hb hnz hal8

theorem authFlexOwn_default_of_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (hb : ptr.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
     ptsTo (ptr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 32#64) .full (leBytes64 1#64 ++ leBytes64 0#64)) ⊢
      AuthFlexOwn (fresh, fresh) block ptr default := by
  have hp0 : ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 1#64) =
      (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64) := by
    simpa [ptsToU64, length_leBytes64] using
      ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by decide)
  have hp16 : ptsTo (ptr + 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) =
      (ptsToU64 (ptr + 16#64) .full 0#64 ∗ ptsToU64 (ptr + 24#64) .full 0#64) := by
    have h := ptsTo_append (addr := ptr + 16#64) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
    have h24 : (ptr + 16#64) + BitVec.ofNat 64 (leBytes64 0#64).length = ptr + 24#64 := by
      rw [length_leBytes64, BitVec.add_assoc]; rfl
    rw [h24] at h; exact h
  have hp32 : ptsTo (ptr + 32#64) .full (leBytes64 1#64 ++ leBytes64 0#64) =
      (ptsToU64 ((ptr + 24#64) + 8#64) .full 1#64 ∗ ptsToU64 ((ptr + 24#64) + 16#64) .full 0#64) := by
    have h32 : ptr + 32#64 = (ptr + 24#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
    have h := ptsTo_append (addr := (ptr + 24#64) + 8#64) (dq := .full) (bs1 := leBytes64 1#64) (bs2 := leBytes64 0#64) (by decide)
    have h40 : ((ptr + 24#64) + 8#64) + BitVec.ofNat 64 (leBytes64 1#64).length = (ptr + 24#64) + 16#64 := by
      rw [length_leBytes64, BitVec.add_assoc]; rfl
    rw [h40] at h; rw [h32]; exact h
  rw [hp0, hp16, hp32]
  have hb24 : (ptr + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt (by change ptr.toNat + 24 < 2 ^ 64; omega)]
    change ptr.toNat + 24 + 24 ≤ 2 ^ 64; omega
  unfold AuthFlexOwn
  refine pure_sepConj_intro_left hb ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64 ∗ ptsToU64 (ptr + 16#64) .full 0#64) ∗
    (ptsToU64 (ptr + 24#64) .full 0#64 ∗ ptsToU64 ((ptr + 24#64) + 8#64) .full 1#64 ∗ ptsToU64 ((ptr + 24#64) + 16#64) .full 0#64)) ?_
  exact sepConj_mono
    (maybeZeroCapByteVec_of_words fresh block ptr 1#64 (by omega) (by decide))
    (maybeZeroCapByteVec_of_words fresh block (ptr + 24#64) 1#64 hb24 (by decide))

theorem niche48_after_stps_flex (fresh : Bool) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (tail : List (BitVec 8)) (hb : ptr.toNat + 48 ≤ 2 ^ 64) (htail : tail.length = 40) :
    let all := leBytes64 vecNoneNicheWord ++ tail
    (ptsTo ptr .full (AtomSep.Pure.writeSlice (all.take 16) 0 (leBytes64 0#64 ++ leBytes64 1#64)) ∗
     ptsTo (ptr + 16#64) .full (AtomSep.Pure.writeSlice ((all.drop 16).take 16) 0 (leBytes64 0#64 ++ leBytes64 0#64)) ∗
     ptsTo (ptr + 32#64) .full (AtomSep.Pure.writeSlice (all.drop 32) 0 (leBytes64 1#64 ++ leBytes64 0#64))) ⊢
      AuthFlexOwn (fresh, fresh) block ptr default := by
  intro all
  have hall_len : all.length = 48 := by dsimp [all]; rw [List.length_append, length_leBytes64, htail]
  rw [writeSlice_zero_exact (by simp [hall_len]),
      writeSlice_zero_exact (by simp [hall_len]),
      writeSlice_zero_exact (by simp [hall_len])]
  exact authFlexOwn_default_of_stps fresh block ptr hb

end LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit
