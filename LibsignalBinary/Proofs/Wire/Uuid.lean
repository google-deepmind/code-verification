/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.WireAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.UuidDefs
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Wire.UuidAux
import GeneratedLean.VDec.WireV5UuidDisplayFmtDecomp

/-!
# `uuid` Formatting Verification (`LibsignalBinary.Proofs.Wire.Uuid`)

Clean-room ProofLib V5 verification of `uuid::fmt::format_simple` and
`<uuid::Uuid as core::fmt::Display>::fmt` from `GeneratedLean.WireAtoms`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.Uuid

open Arm64 (leBytes32 leBytes64 word32OfBytesLE word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk ptsTo ptsToUninit CodeAtomLoaded RODataAtomLoaded
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono_right sepConj_mono_left ptsTo_append)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open AtomSep.Pure (leBytes32_word32OfBytesLE leBytes64_word64OfBytesLE)
open LibsignalBinary.Generated.Wire (
  rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom
  rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom
  cst16_off30Atom)
open LibsignalBinary.Proofs.Wire.UuidAux (uuid_format_simple_any_ok)

export LibsignalBinary.Proofs.Wire.UuidDefs (
  uuidParserTryParseSym uuidTryParseSym uuidDisplayFmtSym formatterWriteStrSym UuidCodeCtx)
export LibsignalBinary.Proofs.Wire.UuidDefs (
  instSepPersistentUuidCodeCtx isAsciiHexByte decodeHexNibble encodeHexNibble decodeHex32Bytes)
export LibsignalBinary.Proofs.Wire.UuidDefs (
  decodeHex32Bytes_length parseHex32 parseHyphenated36 uuidUrnPrefix uuidTryParse)
export LibsignalBinary.Proofs.Wire.UuidDefs (
  uuidFormatSimple uuidFormatSimple_length uuidFormatHyphenatedLower uuidFormatHyphenatedLower_length
  UuidDecodeHex32ResultOwn)
export LibsignalBinary.Proofs.Wire.UuidDefs (
  UuidParserResultOwn UuidTryParseResultOwn formatterWriteStrSpec
  formatterWriteStrSpec_frameX16 formatterWriteStrSpec_frameX30)

/-! ## 1. Public Formatting Specification -/

/-- AAPCS64 contract for `<uuid::Uuid as core::fmt::Display>::fmt(uuidPtr, fmtPtr)`. -/
@[expose] def uuidDisplayFmtSpec {σ : Type} (writeStackNeed : Nat)
    (fmtRecv : BitVec 64 → σ → Bool → SepProp) (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (uuidPtr fmtPtr : BitVec 64) (dq : Dfrac) (uuid : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := 96 + writeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = uuidPtr ∧ rb.x1 = fmtPtr ∧ uuidPtr.toNat + 16 ≤ 2 ^ 64 ∧ uuid.length = 16⌝ ∗
    ptsTo uuidPtr dq uuid ∗ fmtRecv fmtPtr s false
  post := fun _ rb' =>
    ptsTo uuidPtr dq uuid ∗ ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜onWrite s (uuidFormatHyphenatedLower uuid) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ fmtRecv fmtPtr s' failed

/-! ## 2. ProofLib V5 Verification of `<Uuid as Display>::fmt` -/

section V5Proofs

open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.WireV5UuidDisplayFmtDecomp (
  uuidDisplayFmt_l2 uuidDisplayFmt_hints uuidDisplayFmt_ccTable uuidDisplayFmt_lowerSoundWith)

private theorem wpOps_load_slice_w32 {A : V4Arch SepProp} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {F : SepProp}
    (hLog : A.logic = AtomSep.IPM.instIpmLogicAtomSep)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off) (hBound : off + 4 ≤ bs.length)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit rest (.int .w32 (word32OfBytesLE ((bs.drop off).take 4) 0) :: env) k) :
    (ptsTo base dq bs ∗ F) ⊢ wpOps A .erased envCtx cfg ab onExit (.load .w32 addrVar :: rest) env k := by
  have h := @ProofLib.Core.V5.wpOps_load_slice_pulled_erased SepProp A envCtx cfg ab onExit
    .w32 addrVar rest env k (ptsTo base dq bs ∗ F) F base dq bs off
  rw [hLog] at h; exact h rfl hAddr hBound hCont

private theorem wpOps_load_slice_w64 {A : V4Arch SepProp} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {F : SepProp}
    (hLog : A.logic = AtomSep.IPM.instIpmLogicAtomSep)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off) (hBound : off + 8 ≤ bs.length)
    (hCont : (ptsTo base dq bs ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit rest (.int .w64 (word64OfBytesLE ((bs.drop off).take 8) 0) :: env) k) :
    (ptsTo base dq bs ∗ F) ⊢ wpOps A .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  have h := @ProofLib.Core.V5.wpOps_load_slice_pulled_erased SepProp A envCtx cfg ab onExit
    .w64 addrVar rest env k (ptsTo base dq bs ∗ F) F base dq bs off
  rw [hLog] at h; exact h rfl hAddr hBound hCont

private theorem val_asInt_self (w : W) (x : BitVec w.bits) : Val.asInt w (.int w x) = x := by simp [Val.asInt]
private theorem length_encodeLE (w : MemW) (v : Val) : (Val.encodeLE w v).length = w.bytes := by
  cases w <;> cases v <;> simp [Val.encodeLE, MemW.bytes]

private theorem wpOps_store_slice_erased {A : V4Arch SepProp} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {v : Val} {F : SepProp}
    (hLog : A.logic = AtomSep.IPM.instIpmLogicAtomSep)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off) (hVal : envGet env valVar = v)
    (hBound : off + w.bytes ≤ bs.length) (hBsLen : bs.length ≤ 2 ^ 64)
    (hCont : (ptsTo base .full (bs.take off ++ Val.encodeLE w v ++ bs.drop (off + w.bytes)) ∗ F) ⊢
      wpOps A .erased envCtx cfg ab onExit rest env k) :
    (ptsTo base .full bs ∗ F) ⊢ wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  have hsplit : bs = bs.take off ++ ((bs.drop off).take w.bytes ++ bs.drop (off + w.bytes)) := by
    have h1 := (List.take_append_drop w.bytes (bs.drop off)).symm
    rw [List.drop_drop] at h1; rw [← h1, List.take_append_drop]
  have hlen1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hlen2 : ((bs.drop off).take w.bytes).length = w.bytes := by simp [List.length_take]; omega
  have hlenV := length_encodeLE w v
  have h_in : (ptsTo base .full bs ∗ F) ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take w.bytes) ∗
        (ptsTo base .full (bs.take off) ∗
          ptsTo (base + BitVec.ofNat 64 off + BitVec.ofNat 64 w.bytes) .full (bs.drop (off + w.bytes)) ∗ F) := by
    have hA := ptsTo_append (addr := base) (dq := .full) (bs1 := bs.take off)
      (bs2 := (bs.drop off).take w.bytes ++ bs.drop (off + w.bytes)) (by simp [hlen1, hlen2]; omega)
    have hB := ptsTo_append (addr := base + BitVec.ofNat 64 off) (dq := .full)
      (bs1 := (bs.drop off).take w.bytes) (bs2 := bs.drop (off + w.bytes)) (by simp [hlen2]; omega)
    rw [← hsplit, hlen1] at hA; rw [hlen2] at hB; rw [hA, hB]; sep_perm
  refine Entails.trans h_in ?_
  have hstep := wpOps_store_full_pulled_erased (A := A) (envCtx := envCtx) (cfg := cfg) (ab := ab)
    (onExit := onExit) (w := w) (addrVar := addrVar) (valVar := valVar) (rest := rest) (env := env)
    (k := k) (a := base + BitVec.ofNat 64 off) (oldBs := (bs.drop off).take w.bytes) (v := v)
    (F := ptsTo base .full (bs.take off) ∗
      ptsTo (base + BitVec.ofNat 64 off + BitVec.ofNat 64 w.bytes) .full (bs.drop (off + w.bytes)) ∗ F)
    rfl hAddr hVal hlen2 ?_
  · rw [hLog] at hstep; exact hstep
  · rw [hLog]
    refine Entails.trans ?_ hCont
    have hmerge : (ptsTo base .full (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 off) .full (Val.encodeLE w v) ∗
        ptsTo (base + BitVec.ofNat 64 off + BitVec.ofNat 64 w.bytes) .full (bs.drop (off + w.bytes))) ⊢
        ptsTo base .full (bs.take off ++ Val.encodeLE w v ++ bs.drop (off + w.bytes)) := by
      rw [List.append_assoc, ptsTo_append (by simp [hlen1, hlenV]; omega),
        ptsTo_append (by simp [hlenV]; omega), hlen1, hlenV]; exact Entails.refl _
    refine Entails.trans ?_ (sepConj_mono_left F hmerge)
    change (ptsTo (base + BitVec.ofNat 64 off) .full (Val.encodeLE w v) ∗ _) ⊢ _; sep_perm

private theorem add64_assoc_nat (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 (m + n) = (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 n := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem drop_append_ge {α : Type} {a b : List α} {n : Nat} (h : a.length ≤ n) :
    (a ++ b).drop n = b.drop (n - a.length) := by
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

private theorem wpOps_store_splice {A : V4Arch SepProp} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {p t mid bs' : List (BitVec 8)} {off : Nat} {F : SepProp}
    (hLog : A.logic = AtomSep.IPM.instIpmLogicAtomSep)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hp : p.length = off) (hBound : w.bytes ≤ t.length) (hBsLen : (p ++ t).length ≤ 2 ^ 64)
    (hMid : Val.encodeLE w (envGet env valVar) = mid)
    (hEq : p ++ mid ++ t.drop w.bytes = bs')
    (hCont : (ptsTo base .full bs' ∗ F) ⊢ wpOps A .erased envCtx cfg ab onExit rest env k) :
    (ptsTo base .full (p ++ t) ∗ F) ⊢ wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  refine wpOps_store_slice_erased (off := off) hLog hAddr rfl (by simp [hp]; omega) hBsLen ?_
  have hsp : (p ++ t).take off ++ Val.encodeLE w (envGet env valVar) ++ (p ++ t).drop (off + w.bytes) = bs' := by
    rw [hMid, ← hp, List.take_left, drop_append_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    simpa [List.append_assoc] using hEq
  rw [hsp]; exact hCont

private theorem encodeLE_w32_slice (s : List (BitVec 8)) (k : Nat) (hk : k + 4 ≤ s.length) :
    Val.encodeLE .w32 (.int .w32 ((word32OfBytesLE ((s.drop k).take 4) 0).zeroExtend 32)) = (s.drop k).take 4 := by
  simp only [Val.encodeLE, val_asInt_self, show ∀ x : BitVec 32, x.zeroExtend 32 = x from fun _ => by bv_solve]
  rw [leBytes32_word32OfBytesLE (off := 0) (by simp; omega)]; simp [List.take_take]

private theorem encodeLE_w64_slice (s : List (BitVec 8)) (k : Nat) (hk : k + 8 ≤ s.length) :
    Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((s.drop k).take 8) 0)) = (s.drop k).take 8 := by
  simp only [Val.encodeLE, Val.as64]
  rw [leBytes64_word64OfBytesLE (off := 0) (by simp; omega)]; simp [List.take_take]

private theorem reclaim_frame64 (base : BitVec 64) (s36 s4 : List (BitVec 8))
    (h36 : s36.length = 36) (h4 : s4.length = 4) :
    (ptsToUninit base 8 ∗ ptsTo (base + 8#64) .full s36 ∗
      ptsToUninit (base + 44#64) 12 ∗ ptsTo (base + 56#64) .full s4 ∗
      ptsToUninit (base + 60#64) 4) ⊢ |==> ptsToUninit base 64 := by
  have h1 : ptsTo (base + 8#64) .full s36 ⊢ |==> ptsToUninit (base + 8#64) 36 :=
    h36 ▸ AtomSep.ptsTo_uninit_of_full (base + 8#64) s36
  have h2 : ptsTo (base + 56#64) .full s4 ⊢ |==> ptsToUninit (base + 56#64) 4 :=
    h4 ▸ AtomSep.ptsTo_uninit_of_full (base + 56#64) s4
  have hmerge : (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 36 ∗
      ptsToUninit (base + 44#64) 12 ∗ ptsToUninit (base + 56#64) 4 ∗
      ptsToUninit (base + 60#64) 4) ⊢ ptsToUninit base 64 := by
    rw [AtomSep.ptsToUninit_add (addr := base) (m := 60) (n := 4) (by omega),
        AtomSep.ptsToUninit_add (addr := base) (m := 56) (n := 4) (by omega),
        AtomSep.ptsToUninit_add (addr := base) (m := 44) (n := 12) (by omega),
        AtomSep.ptsToUninit_add (addr := base) (m := 8) (n := 36) (by omega)]; sep_perm
  refine Entails.trans (Q := (|==> ptsToUninit (base + 8#64) 36 ∗ |==> ptsToUninit (base + 56#64) 4) ∗
    (ptsToUninit base 8 ∗ ptsToUninit (base + 44#64) 12 ∗ ptsToUninit (base + 60#64) 4))
    (Entails.trans (by sep_perm) (sepConj_mono_left _ (AtomSep.sepConj_mono h1 h2))) ?_
  refine Entails.trans (sepConj_mono_left _ (AtomSep.bupd_sepConj _ _))
    (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (Entails.trans (by sep_perm) hmerge)))

private def displayFmtProg : MidProg :=
  MidProg.add MidProg.empty 2
    { fn := uuidDisplayFmt_l2, cc := 0,
      abPred := FrameChunksAbLayout uuidDisplayFmt_hints.frameSize uuidDisplayFmt_hints.chunks }

private def displayFmtEnv {σ : Type} (pl : LinkPlacement)
    (fmtRecv : BitVec 64 → σ → Bool → SepProp) (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (uuidPtr fmtPtr : BitVec 64) (dq : Dfrac) (uuid : List (BitVec 8)) (s : σ) : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty
    (fun sym =>
      if sym = 0 then pl.atomAddr rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom.id
      else if sym = 1 then pl.symAddr formatterWriteStrSym
      else pl.atomAddr rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id)
    uuidDisplayFmt_ccTable).withCall 0 1
      (mkV4GprSpec 1 3 0
        (fun xs => match xs with
          | [dstPtr, uPtr, upX] =>
            ⌜uPtr = uuidPtr ∧ upX.truncate 32 = 0#32 ∧
              dstPtr.toNat + 32 ≤ 2 ^ 64 ∧ uuidPtr.toNat + 16 ≤ 2 ^ 64 ∧ uuid.length = 16⌝ ∗
            ptsToUninit dstPtr 32 ∗ ptsTo uuidPtr dq uuid
          | _ => ⌜False⌝)
        (fun xs _ => match xs with
          | [dstPtr, _, _] =>
            ptsTo uuidPtr dq uuid ∗ ptsTo dstPtr .full (uuidFormatSimple false uuid)
          | _ => ⌜False⌝))).withCall 1 2
      (mkV4GprSpec 2 3 1
        (fun xs => match xs with
          | [fPtr, strPtr, lenX] =>
            ⌜fPtr = fmtPtr ∧ lenX = 36#64 ∧ strPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
            ptsTo strPtr .full (uuidFormatHyphenatedLower uuid) ∗
            fmtRecv fmtPtr s false
          | _ => ⌜False⌝)
        (fun xs rs => match xs, rs with
          | [_, strPtr, _], [rv] =>
            ptsTo strPtr .full (uuidFormatHyphenatedLower uuid) ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜onWrite s (uuidFormatHyphenatedLower uuid) s' failed ∧
                rv.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              fmtRecv fmtPtr s' failed
          | _, _ => ⌜False⌝))

private theorem display_fmt_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {σ : Type}
    (fmtRecv : BitVec 64 → σ → Bool → SepProp) (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (uuidPtr fmtPtr : BitVec 64) (dq : Dfrac) (uuid : List (BitVec 8)) (s : σ)
    (huuid : uuidPtr.toNat + 16 ≤ 2 ^ 64) (hlen : uuid.length = 16) :
    (ptsTo uuidPtr dq uuid ∗ fmtRecv fmtPtr s false) ⊢
    wpProgCall arm64V4Arch .erased displayFmtProg
      (displayFmtEnv pl fmtRecv onWrite uuidPtr fmtPtr dq uuid s)
      { tlsBase := 0#64 } (fun o _ => onExit o) 2 0
      [.int .w64 uuidPtr, .int .w64 fmtPtr]
      (fun rets => match rets with
        | [.int .w64 rv] =>
          ptsTo uuidPtr dq uuid ∗ ∃ₛ failed : Bool, ∃ₛ s' : σ,
            ⌜onWrite s (uuidFormatHyphenatedLower uuid) s' failed ∧
              rv.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
            fmtRecv fmtPtr s' failed
        | _ => ⌜False⌝) := by
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [8, 32, 4, 12, 4, 4]
  prog_steps
  change ((ptsTo uuidPtr dq uuid ∗ fmtRecv fmtPtr s false) ∗
    ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗
    ((ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 32 ∗ ptsToUninit (ab 0 + 40#64) 4 ∗
      ptsToUninit (ab 0 + 44#64) 12 ∗ ptsToUninit (ab 0 + 56#64) 4 ∗ ptsToUninit (ab 0 + 60#64) 4) ∗
      AtomSep.emp)) ⊢ _
  rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
  refine pure_sepConj_elim_left fun hAb => ?_
  prog_ext_call! => _
  · exact ⟨rfl, rfl, by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega, huuid, hlen⟩
  · have hs0 : (uuidFormatSimple false uuid).length = 32 := uuidFormatSimple_length false uuid
    generalize hs0_def : uuidFormatSimple false uuid = s0 at hs0 ⊢
    rw [AtomSep.sepConj_comm (ptsTo uuidPtr dq uuid), AtomSep.sepConj_assoc]
    prog_steps
    refine wpOps_load_slice_w32 (off := 28) rfl (add64_assoc_nat (ab 0) 8 28) (by simp [hs0]) ?_; repeat prog_pure
    -- Store `s0[0..8]` at off 0 (preserves `s0`), then load `s0[8..12]`, `s0[12..16]`, spill `s0[28..32]` at `ab 0 + 56`
    refine wpOps_store_slice_erased (off := 0) rfl (add64_assoc_nat (ab 0) 8 0) rfl (by simp [hs0, MemW.bytes]) (by simp [hs0]) ?_
    rw [show s0.take 0 ++ Val.encodeLE .w64 (envGet _ 11) ++ s0.drop (0 + MemW.w64.bytes) = s0 by
      simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.encodeLE, Val.decodeLE, Val.as64, MemW.bytes]
      rw [leBytes64_word64OfBytesLE (off := 0) (by simp [hs0])]; simp [List.take_take, List.take_append_drop]]
    repeat prog_pure
    refine wpOps_load_slice_w32 (off := 8) rfl (add64_assoc_nat (ab 0) 8 8) (by simp [hs0]) ?_; repeat prog_pure
    refine wpOps_load_slice_w32 (off := 12) rfl (add64_assoc_nat (ab 0) 8 12) (by simp [hs0]) ?_; repeat prog_pure
    prog_store; rw [AtomSep.sepConj_comm (ptsTo (ab 0 + 56#64) _ _), AtomSep.sepConj_assoc]; repeat prog_pure
    -- Hyphen at 8, `s0[8..12]` at 9, load `s0[16..20]` at 16, store `s0[12..16]` at 14, load `s0[20..28]` at 20
    rw [show ptsTo (ab 0 + 8#64) .full s0 = ptsTo (ab 0 + 8#64) .full (s0.take 8 ++ s0.drop 8) by
      rw [List.take_append_drop]]
    refine wpOps_store_splice (off := 8) (mid := [45#8]) (bs' := (s0.take 8 ++ [45#8]) ++ s0.drop 9)
      rfl (add64_assoc_nat (ab 0) 8 8) (by simp [hs0]) (by simp [hs0, MemW.bytes]) (by simp [hs0])
      (by simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Val.encodeLE, val_asInt_self])
      (by simp [MemW.bytes, List.drop_drop, List.append_assoc]) ?_
    repeat prog_pure
    refine wpOps_store_splice (off := 9) (mid := (s0.drop 8).take 4) (bs' := (s0.take 8 ++ [45#8] ++ (s0.drop 8).take 4) ++ s0.drop 13)
      rfl (add64_assoc_nat (ab 0) 8 9) (by simp [hs0]) (by simp [hs0, MemW.bytes]) (by simp [hs0])
      (by dsimp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          exact encodeLE_w32_slice s0 8 (by omega))
      (by simp [MemW.bytes, List.drop_drop, List.append_assoc]) ?_
    repeat prog_pure
    refine wpOps_load_slice_w32 (off := 16) rfl (add64_assoc_nat (ab 0) 8 16) (by simp [hs0]) ?_; repeat prog_pure
    rw [show ptsTo (ab 0 + 8#64) .full ((s0.take 8 ++ [45#8] ++ (s0.drop 8).take 4) ++ s0.drop 13) =
        ptsTo (ab 0 + 8#64) .full ((s0.take 8 ++ [45#8] ++ (s0.drop 8).take 4 ++ (s0.drop 13).take 1) ++ s0.drop 14) by
      simp only [List.append_assoc]
      rw [show (14 : Nat) = 13 + 1 from rfl, ← List.drop_drop, List.take_append_drop]]
    refine wpOps_store_splice (off := 14) (mid := (s0.drop 12).take 4)
      (bs' := (s0.take 8 ++ [45#8] ++ (s0.drop 8).take 4) ++ ((s0.drop 13).take 1 ++ (s0.drop 12).take 4 ++ s0.drop 18))
      rfl (add64_assoc_nat (ab 0) 8 14) (by simp [hs0]) (by simp [hs0, MemW.bytes]) (by simp [hs0])
      (by dsimp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          exact encodeLE_w32_slice s0 12 (by omega))
      (by simp [MemW.bytes, List.drop_drop, List.append_assoc]) ?_
    repeat prog_pure
    refine wpOps_load_slice_w64 (off := 20) rfl (add64_assoc_nat (ab 0) 8 20) (by simp [hs0]) ?_; repeat prog_pure
    -- Hyphens at 13, 18, `s0[16..20]` at 19, hyphen at 23, `s0[20..28]` at 24
    refine wpOps_store_splice (off := 13) (mid := [45#8]) (bs' := (s0.take 8 ++ [45#8] ++ (s0.drop 8).take 4 ++ [45#8] ++ (s0.drop 12).take 4) ++ s0.drop 18)
      rfl (add64_assoc_nat (ab 0) 8 13) (by simp [hs0]) (by simp [hs0, MemW.bytes]) (by simp [hs0])
      (by simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Val.encodeLE, val_asInt_self])
      (by rw [show ((s0.drop 13).take 1 ++ (s0.drop 12).take 4 ++ s0.drop 18).drop MemW.w8.bytes =
            (s0.drop 12).take 4 ++ s0.drop 18 by
          rw [List.append_assoc, drop_append_ge (by simp [hs0, MemW.bytes])]; simp [hs0, MemW.bytes]]
          simp [List.append_assoc]) ?_
    repeat prog_pure
    refine wpOps_store_splice (off := 18) (mid := [45#8]) (bs' := (s0.take 8 ++ [45#8] ++ (s0.drop 8).take 4 ++ [45#8] ++ (s0.drop 12).take 4 ++ [45#8]) ++ s0.drop 19)
      rfl (add64_assoc_nat (ab 0) 8 18) (by simp [hs0]) (by simp [hs0, MemW.bytes]) (by simp [hs0])
      (by simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Val.encodeLE, val_asInt_self])
      (by simp [MemW.bytes, List.drop_drop, List.append_assoc]) ?_
    repeat prog_pure
    refine wpOps_store_splice (off := 19) (mid := (s0.drop 16).take 4)
      (bs' := (s0.take 8 ++ [45#8] ++ (s0.drop 8).take 4 ++ [45#8] ++ (s0.drop 12).take 4 ++ [45#8] ++ (s0.drop 16).take 4) ++ s0.drop 23)
      rfl (add64_assoc_nat (ab 0) 8 19) (by simp [hs0]) (by simp [hs0, MemW.bytes]) (by simp [hs0])
      (by dsimp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          rw [show (((s0.take 8 ++ [45#8] ++ (s0.drop 8).take 4) ++ s0.drop 13).drop 16).take 4 = (s0.drop 16).take 4 by
            rw [drop_append_ge (by simp [hs0])]; simp [hs0, List.drop_drop]]
          exact encodeLE_w32_slice s0 16 (by omega))
      (by simp [MemW.bytes, List.drop_drop, List.append_assoc]) ?_
    repeat prog_pure
    refine wpOps_store_splice (off := 23) (mid := [45#8])
      (bs' := (s0.take 8 ++ [45#8] ++ (s0.drop 8).take 4 ++ [45#8] ++ (s0.drop 12).take 4 ++ [45#8] ++ (s0.drop 16).take 4 ++ [45#8]) ++ s0.drop 24)
      rfl (add64_assoc_nat (ab 0) 8 23) (by simp [hs0]) (by simp [hs0, MemW.bytes]) (by simp [hs0])
      (by simp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Val.encodeLE, val_asInt_self])
      (by simp [MemW.bytes, List.drop_drop, List.append_assoc]) ?_
    repeat prog_pure
    refine wpOps_store_splice (off := 24) (mid := (s0.drop 20).take 8)
      (bs' := s0.take 8 ++ [45#8] ++ (s0.drop 8).take 4 ++ [45#8] ++ (s0.drop 12).take 4 ++ [45#8] ++ (s0.drop 16).take 4 ++ [45#8] ++ (s0.drop 20).take 8)
      rfl (add64_assoc_nat (ab 0) 8 24) (by simp [hs0]) (by simp [hs0, MemW.bytes]) (by simp [hs0])
      (by dsimp only [envGet, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          rw [show (((s0.take 8 ++ [45#8] ++ (s0.drop 8).take 4) ++ ((s0.drop 13).take 1 ++ (s0.drop 12).take 4 ++ s0.drop 18)).drop 20).take 8 = (s0.drop 20).take 8 by
            rw [drop_append_ge (by simp [hs0]), show 20 - (s0.take 8 ++ [45#8] ++ (s0.drop 8).take 4).length = 7 by simp [hs0],
              List.append_assoc, drop_append_ge (by simp [hs0]), show 7 - ((s0.drop 13).take 1).length = 6 by simp [hs0],
              drop_append_ge (by simp [hs0]), show 6 - ((s0.drop 12).take 4).length = 2 by simp [hs0], List.drop_drop]]
          exact encodeLE_w64_slice s0 20 (by omega))
      (by have h0 : (s0.drop 24).drop MemW.w64.bytes = [] := by simp [MemW.bytes, List.drop_drop, hs0]
          simp [h0, List.append_assoc]) ?_
    prog_steps
    -- Merge 32B (`ab 0 + 8`) + 4B (`ab 0 + 40`) into 36B `uuidFormatHyphenatedLower uuid`
    have hmerge36 :
        (ptsTo (ab 0 + 8#64) .full (s0.take 8 ++ [45#8] ++ (s0.drop 8).take 4 ++ [45#8] ++
            (s0.drop 12).take 4 ++ [45#8] ++ (s0.drop 16).take 4 ++ [45#8] ++ (s0.drop 20).take 8) ∗
          ptsTo (ab 0 + 40#64) .full (Val.encodeLE .w32 (.int .w32 (word32OfBytesLE ((s0.drop 28).take 4) 0)))) ⊢
        ptsTo (ab 0 + 8#64) .full (uuidFormatHyphenatedLower uuid) := by
      let b32 := s0.take 8 ++ [45#8] ++ (s0.drop 8).take 4 ++ [45#8] ++
        (s0.drop 12).take 4 ++ [45#8] ++ (s0.drop 16).take 4 ++ [45#8] ++ (s0.drop 20).take 8
      have hlen32 : b32.length = 32 := by simp [b32, hs0]
      have htail : Val.encodeLE .w32 (.int .w32 (word32OfBytesLE ((s0.drop 28).take 4) 0)) = s0.drop 28 := by
        simp only [Val.encodeLE, val_asInt_self]; rw [leBytes32_word32OfBytesLE (off := 0) (by simp [hs0])]
        simp [List.take_of_length_le, hs0]
      have h36 : b32 ++ s0.drop 28 = uuidFormatHyphenatedLower uuid := by
        dsimp only [b32, uuidFormatHyphenatedLower]; rw [hs0_def]
        have htail20 : (s0.drop 20).take 8 ++ s0.drop 28 = s0.drop 20 := by
          rw [show (28 : Nat) = 20 + 8 from rfl, ← List.drop_drop, List.take_append_drop]
        simp only [List.append_assoc, htail20]
      rw [htail, ← h36, ptsTo_append (bs1 := b32) (bs2 := s0.drop 28) (by simp [hlen32, hs0]), hlen32,
        ← add64_assoc_nat (ab 0) 8 32]; exact Entails.refl _
    rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (ptsTo (ab 0 + 40#64) _ _)]
    refine Entails.trans (sepConj_mono_left _ hmerge36) ?_
    refine arm64WpProgOps_call_ext (hNone := rfl) (hExt := Or.inl ⟨rfl, rfl, rfl⟩)
      (F := ptsTo uuidPtr dq uuid ∗
        ((ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 44#64) 12 ∗ ptsToUninit (ab 0 + 60#64) 4) ∗ AtomSep.emp) ∗
        ptsTo (ab 0 + 56#64) .full (Val.encodeLE .w32 (.int .w32 (word32OfBytesLE ((s0.drop 28).take 4) 0)))) ?_ ?_
    · change _ ⊢ (⌜fmtPtr = fmtPtr ∧ 36#64 = 36#64 ∧ (ab 0 + 8#64).toNat + 36 ≤ 2 ^ 64⌝ ∗
        ptsTo (ab 0 + 8#64) .full (uuidFormatHyphenatedLower uuid) ∗ fmtRecv fmtPtr s false) ∗ _
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega⟩ (Entails.refl _)))
      sep_perm
    · intro rets
      rcases rets with _ | ⟨v, _ | _⟩
      · change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim
      · rcases v with ⟨w, r0⟩ | _ | _
        · cases w <;> try (change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim)
          change ((ptsTo (ab 0 + 8#64) .full (uuidFormatHyphenatedLower uuid) ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜onWrite s (uuidFormatHyphenatedLower uuid) s' failed ∧
                r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ fmtRecv fmtPtr s' failed) ∗ _) ⊢ _
          prog_steps
          have h36len := uuidFormatHyphenatedLower_length uuid
          have h4len := length_encodeLE .w32 (.int .w32 (word32OfBytesLE ((s0.drop 28).take 4) 0))
          generalize uuidFormatHyphenatedLower uuid = s36 at h36len ⊢
          generalize Val.encodeLE .w32 (.int .w32 (word32OfBytesLE ((s0.drop 28).take 4) 0)) = s4 at h4len ⊢
          change _ ⊢ |==> ((⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 64 ∗ AtomSep.emp)) ∗
            (ptsTo uuidPtr dq uuid ∗ ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜onWrite s s36 s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ fmtRecv fmtPtr s' failed))
          refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_left _ (pure_sepConj_intro_left hAb (Entails.refl _))))
          refine Entails.trans (Q := (|==> ptsToUninit (ab 0) 64) ∗
            (AtomSep.emp ∗ (ptsTo uuidPtr dq uuid ∗ ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜onWrite s s36 s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ fmtRecv fmtPtr s' failed)))
            (Entails.trans (by sep_perm) (sepConj_mono_left _ (reclaim_frame64 (ab 0) s36 s4 h36len h4len)))
            (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm)))
        · change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim
        · change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim
      · rcases v with ⟨w, _⟩ | _ | _ <;> try (change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim)
        cases w <;> (change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim)

theorem uuid_display_fmt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (writeStackNeed : Nat) (fmtRecv : BitVec 64 → σ → Bool → SepProp)
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (uuidPtr fmtPtr : BitVec 64) (dq : Dfrac) (uuid : List (BitVec 8)) (s : σ)
    (hsym : pl.symAddr uuidDisplayFmtSym =
      pl.atomAddr rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom pl)
    (hcode_fs : ctx ⊢ CodeAtomLoaded rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded cst16_off30Atom pl)
    (hven_fs : pl.veneerAt rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id 0x20 = none)
    (hven_ws : pl.veneerAt rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id 0x74 = none)
    (hwrite_str : ∀ strPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr formatterWriteStrSym) ctx
        (formatterWriteStrSpec writeStackNeed fmtRecv onWrite fmtPtr strPtr .full
          (uuidFormatHyphenatedLower uuid) s)) :
    AbiCallOk onExit (pl.symAddr uuidDisplayFmtSym) ctx
      (uuidDisplayFmtSpec writeStackNeed fmtRecv onWrite uuidPtr fmtPtr dq uuid s) := by
  rw [hsym]
  let stackOf : SymId → Nat := fun sym => if sym = 0 then 0 else if sym = 1 then writeStackNeed else 96 + writeStackNeed
  let ext := displayFmtEnv pl fmtRecv onWrite uuidPtr fmtPtr dq uuid s
  have hws_any : AbiCallOk onExit (pl.symAddr formatterWriteStrSym) ctx
      { stackNeed := writeStackNeed
        pre := fun rb => ⌜rb.x0 = fmtPtr ∧ rb.x2 = 36#64 ∧ rb.x1.toNat + 36 ≤ 2 ^ 64⌝ ∗
          ptsTo rb.x1 .full (uuidFormatHyphenatedLower uuid) ∗ fmtRecv fmtPtr s false
        post := fun rb rb' => ptsTo rb.x1 .full (uuidFormatHyphenatedLower uuid) ∗
          ∃ₛ failed : Bool, ∃ₛ s' : σ, ⌜onWrite s (uuidFormatHyphenatedLower uuid) s' failed ∧
            rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ fmtRecv fmtPtr s' failed } := by
    rw [AbiCallOk.def_iff]; intro rb cap hsp hcap
    have h0 := hwrite_str rb.x1; rw [AbiCallOk.def_iff] at h0
    refine AtomSep.Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      (fun _ => Entails.refl _) (h0 rb cap hsp hcap)
    dsimp only [formatterWriteStrSpec]; rw [uuidFormatHyphenatedLower_length]
    exact pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => pure_sepConj_intro_left ⟨h1, rfl, h2, h3⟩ (Entails.refl _)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty _ _ _)
        rfl (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
        (uuid_format_simple_any_ok uuidPtr dq uuid hcode_fs hro))
      rfl (Nat.le_refl writeStackNeed) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hws_any
  have hVen : ctx ⊢ AtomVeneersLoaded rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom pl :=
    Entails.trans (by rw [← AtomSep.emp_sepConj ctx]; exact AtomSep.sepConj_elim_left _ _)
      (atomVeneersLoaded_of_relocs fun r hr _ => by
        simp only [rNvXs_NtCs5kWHGNG4FWL_4uuid3fmtNtB6_4UuidNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom,
          List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> first | exact hven_fs | exact hven_ws)
  have hLinked : Arm64ProgLinked onExit ctx displayFmtProg ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx _ _ _ hEnv =>
      uuidDisplayFmt_lowerSoundWith onExit pl ctx envCtx writeStackNeed (fun d => stackOf d.sym) hcode hVen
        (fun d hd => by
          simp only [uuidDisplayFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;> dsimp [stackOf] <;> omega)
        (fun d calleeCc sig spec hd hLk hSig hCall => by
          simp only [uuidDisplayFmt_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · refine ⟨rfl, ?_⟩
            have hid : LibsignalBinary.Generated.Wire.rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtomId =
                rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtom.id := rfl
            rw [show pl.resolveTarget (.atom LibsignalBinary.Generated.Wire.rNvNtCs5kWHGNG4FWL_4uuid3fmt13format_simpleAtomId 0) 0 = ext.symAddr 0 by
              simp [ext, displayFmtEnv, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
                LinkPlacement.resolveTarget, LinkPlacement.targetBase, hid, BitVec.ofInt, BitVec.add_zero]]
            exact hEnv 0 1 calleeCc sig spec hLk hSig hCall
          · refine ⟨rfl, ?_⟩
            rw [show pl.resolveTarget (.sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_str" false) 0 = ext.symAddr 1 by
              simp [ext, displayFmtEnv, ProofLib.Arm64.V4.Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
                LinkPlacement.resolveTarget, LinkPlacement.targetBase, formatterWriteStrSym, BitVec.ofInt, BitVec.add_zero]]
            exact hEnv 1 2 calleeCc sig spec hLk hSig hCall)
  refine abiCallOk_of_wpProgCall_gpr (sym := 2) (ccId := 0) (nArgs := 2) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl (96 + writeStackNeed))
    (fun | [x0, x1] => ⌜x0 = uuidPtr ∧ x1 = fmtPtr ∧ uuidPtr.toNat + 16 ≤ 2 ^ 64 ∧ uuid.length = 16⌝ ∗
            ptsTo uuidPtr dq uuid ∗ fmtRecv fmtPtr s false
         | _ => ⌜False⌝)
    (fun | _, [rv] => ptsTo uuidPtr dq uuid ∗ ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜onWrite s (uuidFormatHyphenatedLower uuid) s' failed ∧
                rv.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ fmtRecv fmtPtr s' failed
         | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun xs hlen => by
      match xs with
      | [x0, x1] =>
        dsimp only [List.map]; rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hu, hl⟩ => ?_; subst hx0 hx1
        refine Entails.trans (AtomSep.sepConj_elim_left _ ctx)
          (Entails.trans (display_fmt_wp (onExit := onExit) (pl := pl) fmtRecv onWrite x0 x1 dq uuid s hu hl) ?_)
        refine wpProgCall_mono arm64V4Arch .erased displayFmtProg ext { tlsBase := 0#64 } (fun o _ => onExit o) fun rets => ?_
        rcases rets with _ | ⟨v, _ | _⟩
        · exact AtomSep.pure_elim False.elim
        · rcases v with ⟨w, rv⟩ | _ | _
          · cases w <;> try exact AtomSep.pure_elim False.elim
            simp [matchGprList]; exact Entails.refl _
          · exact AtomSep.pure_elim False.elim
          · exact AtomSep.pure_elim False.elim
        · rcases v with ⟨w, _⟩ | _ | _ <;> try exact AtomSep.pure_elim False.elim
          cases w <;> exact AtomSep.pure_elim False.elim
      | [] | [_] | _ :: _ :: _ :: _ => simp at hlen

end V5Proofs

end LibsignalBinary.Proofs.Wire.Uuid
