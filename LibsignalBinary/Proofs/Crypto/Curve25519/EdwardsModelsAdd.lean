/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import GeneratedLean.VDec.C25519V5EdAddProjNielsDecomp
import GeneratedLean.VDec.C25519V5EdSubProjNielsDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath
import ProofLib.Arm64.V5

/-!
# Verification of Twisted Edwards Projective Niels `add` & `sub` (`EdwardsModelsAdd`)

Proves shared curve-model helpers and `0-sorry` `AbiCallOk` contracts via ProofLib V5
(`MidProg` Tier 0 over `C25519V5EdAddProjNielsDecomp` and `C25519V5EdSubProjNielsDecomp`) for:
1. `<&EdwardsPoint as Add<&ProjectiveNielsPoint>>::add` (`ed_add_proj_niels_atom_ok`), and
2. `<&EdwardsPoint as Sub<&ProjectiveNielsPoint>>::sub` (`ed_sub_proj_niels_atom_ok`)
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails emp
  ptsTo ptsToUninit ptsTo_append ptsTo_uninit_of_full
  sepConj_assoc sepConj_elim_left sepConj_elim_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Common (EdPoint edAdd edSub)
open ProofLib.V4 (Val V4Fn CallConv CallConvTable V4CallSpec)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64AbiLowerSoundTermNoTpidrWith
  FrameChunksAbLayout callConvToCallSig? readCallConvArgs readCallConvRets
  arm64V4Arch
)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (
  Arm64ExtSound arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall abiCallOk_seam_fnSpecAt mkV4SretSpec wpProgOps_call_ext_sret
)
open LibsignalBinary.Generated.Crypto (
  rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom
  rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 Fe51Wide Fe51Tight fe51ToFp mask51 bias16_0 bias16_k
  fe51Bytes fe51Add fe51Add_wide_of_tight fe51Sub fe51Sub_props fe51MulSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes ed51PtsTo ptsTo_ed51Bytes_eq Ed51Valid
  Completed51Point completed51Bytes Completed51Valid
  ProjNiels51 projNiels51Bytes ProjNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec edAddProjNielsSpec edSubProjNielsSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  fe51Double edAddProjNiels_completed_valid edSubProjNiels_completed_valid
  ptsTo_projNiels51Bytes_eq bv64_sub_add_eq bv64_zext32_trunc32_shr51
)
open GeneratedLean.VDec.C25519V5EdAddProjNielsDecomp (
  c25519EdAddProjNiels_cc c25519EdAddProjNiels_ccTable c25519EdAddProjNiels_hints
  c25519EdAddProjNiels_l2 c25519EdAddProjNiels_lowerSoundWith
)
open GeneratedLean.VDec.C25519V5EdSubProjNielsDecomp (
  c25519EdSubProjNiels_cc c25519EdSubProjNiels_ccTable c25519EdSubProjNiels_hints
  c25519EdSubProjNiels_l2 c25519EdSubProjNiels_lowerSoundWith
)

/-! ## 1. Shared Call-Site Offset Lists & Helpers -/

@[expose] def edProjNielsCallOffsets : List Nat := [0xe0, 0xf0, 0x100, 0x110]

@[expose] def edAffineNielsCallOffsets : List Nat := [0xe0, 0xf0, 0x100]

theorem fe51Add_comm (a b : Fe51) : fe51Add a b = fe51Add b a := by
  dsimp only [fe51Add]; congr 1 <;> exact BitVec.add_comm _ _

theorem zext64_trunc32_19 : BitVec.zeroExtend 64 (BitVec.truncate 32 19#64) = 19#64 := rfl
theorem lit_bias16_0 : (36028797018963664#64 : BitVec 64) = bias16_0 := rfl
theorem lit_bias16_k : (36028797018963952#64 : BitVec 64) = bias16_k := rfl
theorem lit_mask51 : (2251799813685247#64 : BitVec 64) = mask51 := rfl

private abbrev addProjAtom :=
  rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom

private abbrev subProjAtom :=
  rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom

private theorem atomVeneersLoaded_of_offsets {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp}
    (offs : List Nat)
    (hcov : atom.relocs.all
      (fun r => decide (r.kind ≠ .call26 ∧ r.kind ≠ .jump26) || offs.contains r.offset) = true)
    (hven : ∀ off ∈ offs, pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomVeneersLoaded atom pl := by
  refine Entails.trans (Entails.trans (Entails.of_eq (AtomSep.sepConj_emp ctx).symm) (sepConj_elim_right ctx emp))
    (atomVeneersLoaded_of_relocs ?_)
  intro r hmem hkind
  have hall := List.all_eq_true.mp hcov r hmem
  rcases Bool.or_eq_true_iff.mp hall with hne | hin
  · exfalso
    have ⟨h1, h2⟩ := decide_eq_true_eq.mp hne
    exact hkind.elim h1 h2
  · exact hven r.offset (List.contains_iff_mem.mp hin)

private theorem ptr_off_bnd {p : BitVec 64} {total : Nat} (off : Nat)
    (hp : p.toNat + total ≤ 2 ^ 64) (hle : off + 40 ≤ total := by decide) :
    (p + BitVec.ofNat 64 off).toNat + 40 ≤ 2 ^ 64 := by
  have h1 : off < 2 ^ 64 := by omega
  have h2 : (p + BitVec.ofNat 64 off).toNat = (p.toNat + off) % 2 ^ 64 := by
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt h1]
  rw [h2, Nat.mod_eq_of_lt (by omega)]; omega

private theorem fe51Bytes_eq_u64x5 (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsTo p dq (Arm64.leBytes64 fe.l0) ∗ ptsTo (p + 8#64) dq (Arm64.leBytes64 fe.l1) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes64 fe.l2) ∗ ptsTo (p + 24#64) dq (Arm64.leBytes64 fe.l3) ∗
       ptsTo (p + 32#64) dq (Arm64.leBytes64 fe.l4)) := by
  dsimp only [fe51Bytes]; simp only [List.append_assoc]
  iterate 4 (rw [ptsTo_append (by simp)])
  simp only [ProofLib.Core.V5.leBytes64_len, BitVec.add_assoc, BitVec.reduceAdd]

private theorem ed51_split_xy_zt (p : BitVec 64) (dq : Dfrac) (pt : Ed51Point) :
    ptsTo p dq (ed51Bytes pt) =
      (ptsTo p dq (Arm64.leBytes64 pt.X.l0) ∗ ptsTo (p + 8#64) dq (Arm64.leBytes64 pt.X.l1) ∗
       ptsTo (p + 16#64) dq (Arm64.leBytes64 pt.X.l2) ∗ ptsTo (p + 24#64) dq (Arm64.leBytes64 pt.X.l3) ∗
       ptsTo (p + 32#64) dq (Arm64.leBytes64 pt.X.l4) ∗ ptsTo (p + 40#64) dq (Arm64.leBytes64 pt.Y.l0) ∗
       ptsTo (p + 48#64) dq (Arm64.leBytes64 pt.Y.l1) ∗ ptsTo (p + 56#64) dq (Arm64.leBytes64 pt.Y.l2) ∗
       ptsTo (p + 64#64) dq (Arm64.leBytes64 pt.Y.l3) ∗ ptsTo (p + 72#64) dq (Arm64.leBytes64 pt.Y.l4) ∗
       ptsTo (p + 80#64) dq (fe51Bytes pt.Z) ∗ ptsTo (p + 120#64) dq (fe51Bytes pt.T)) := by
  rw [ptsTo_ed51Bytes_eq]; dsimp only [ed51PtsTo]
  rw [fe51Bytes_eq_u64x5 p, fe51Bytes_eq_u64x5 (p + 40#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem fe51_join_off (base : BitVec 64) (off : Nat) (fe : Fe51) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (Val.encodeLE .w64 (.int .w64 fe.l0)) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 8)) .full (Val.encodeLE .w64 (.int .w64 fe.l1)) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (Val.encodeLE .w64 (.int .w64 fe.l2)) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 24)) .full (Val.encodeLE .w64 (.int .w64 fe.l3)) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 32)) .full (Val.encodeLE .w64 (.int .w64 fe.l4))) ⊢
    ptsTo (base + BitVec.ofNat 64 off) .full (fe51Bytes fe) := by
  refine Entails.of_eq ?_
  have h := fe51Bytes_eq_u64x5 (base + BitVec.ofNat 64 off) .full fe
  simp only [ProofLib.Core.V5.bv64_add_ofNat] at h; exact h.symm

private theorem fe51_reclaim (p : BitVec 64) (fe : Fe51) :
    ptsTo p .full (fe51Bytes fe) ⊢ |==> ptsToUninit p 40 := by
  simpa [fe51Bytes] using ptsTo_uninit_of_full p (fe51Bytes fe)

private theorem ptsTo_completed51_encodeLE_u64x20 (p : BitVec 64) (c : Completed51Point) :
    (ptsTo p .full (Val.encodeLE .w64 (.int .w64 c.X.l0)) ∗ ptsTo (p + 8#64) .full (Val.encodeLE .w64 (.int .w64 c.X.l1)) ∗
     ptsTo (p + 16#64) .full (Val.encodeLE .w64 (.int .w64 c.X.l2)) ∗ ptsTo (p + 24#64) .full (Val.encodeLE .w64 (.int .w64 c.X.l3)) ∗
     ptsTo (p + 32#64) .full (Val.encodeLE .w64 (.int .w64 c.X.l4)) ∗ ptsTo (p + 40#64) .full (Val.encodeLE .w64 (.int .w64 c.Y.l0)) ∗
     ptsTo (p + 48#64) .full (Val.encodeLE .w64 (.int .w64 c.Y.l1)) ∗ ptsTo (p + 56#64) .full (Val.encodeLE .w64 (.int .w64 c.Y.l2)) ∗
     ptsTo (p + 64#64) .full (Val.encodeLE .w64 (.int .w64 c.Y.l3)) ∗ ptsTo (p + 72#64) .full (Val.encodeLE .w64 (.int .w64 c.Y.l4)) ∗
     ptsTo (p + 80#64) .full (Val.encodeLE .w64 (.int .w64 c.Z.l0)) ∗ ptsTo (p + 88#64) .full (Val.encodeLE .w64 (.int .w64 c.Z.l1)) ∗
     ptsTo (p + 96#64) .full (Val.encodeLE .w64 (.int .w64 c.Z.l2)) ∗ ptsTo (p + 104#64) .full (Val.encodeLE .w64 (.int .w64 c.Z.l3)) ∗
     ptsTo (p + 112#64) .full (Val.encodeLE .w64 (.int .w64 c.Z.l4)) ∗ ptsTo (p + 120#64) .full (Val.encodeLE .w64 (.int .w64 c.T.l0)) ∗
     ptsTo (p + 128#64) .full (Val.encodeLE .w64 (.int .w64 c.T.l1)) ∗ ptsTo (p + 136#64) .full (Val.encodeLE .w64 (.int .w64 c.T.l2)) ∗
     ptsTo (p + 144#64) .full (Val.encodeLE .w64 (.int .w64 c.T.l3)) ∗ ptsTo (p + 152#64) .full (Val.encodeLE .w64 (.int .w64 c.T.l4))) ⊢
    ptsTo p .full (completed51Bytes c) := by
  refine Entails.of_eq (Eq.symm ?_)
  dsimp only [completed51Bytes]; simp only [List.append_assoc]
  iterate 3 (rw [ptsTo_append (by simp [fe51Bytes])])
  simp only [fe51Bytes, List.length_append, ProofLib.Core.V5.leBytes64_len, BitVec.add_assoc]
  change ptsTo p .full (fe51Bytes c.X) ∗ ptsTo (p + 40#64) .full (fe51Bytes c.Y) ∗
    ptsTo (p + 80#64) .full (fe51Bytes c.Z) ∗ ptsTo (p + 120#64) .full (fe51Bytes c.T) = _
  rw [fe51Bytes_eq_u64x5 p, fe51Bytes_eq_u64x5 (p + 40#64),
      fe51Bytes_eq_u64x5 (p + 80#64), fe51Bytes_eq_u64x5 (p + 120#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; rfl

private def fe51Limb (fe : Fe51) : Fin 5 → BitVec 64
  | 0 => fe.l0 | 1 => fe.l1 | 2 => fe.l2 | 3 => fe.l3 | 4 => fe.l4

private theorem fe51Bytes_slice (fe : Fe51) (i : Fin 5) :
    ((fe51Bytes fe).drop (8 * i.val)).take 8 = Arm64.leBytes64 (fe51Limb fe i) := by
  have hlen : ∀ x : BitVec 64, (Arm64.leBytes64 x).length = 8 := ProofLib.Core.V5.leBytes64_len
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ =>
    simp [fe51Bytes, fe51Limb, List.drop_append,
      List.drop_of_length_le, List.take_of_length_le, hlen]

private theorem wpOps_load_fe51_head
    {prog : MidProg} {ext : Arm64EnvCtx} {cfg : arm64V4Arch.CallCfg}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {addrVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {F : SepProp} {base : BitVec 64} {dq : Dfrac} {fe : Fe51} (i : Fin 5)
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = base + BitVec.ofNat 64 (8 * i.val))
    (hCont : (ptsTo base dq (fe51Bytes fe) ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 (fe51Limb fe i) :: env) k) :
    (ptsTo base dq (fe51Bytes fe) ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) (.load .w64 addrVar :: rest) env k := by
  refine ProofLib.Core.V5.wpOps_load_slice_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o))
    (w := .w64) hAddr
    (by have hlen : (fe51Bytes fe).length = 40 := by simp [fe51Bytes]
        rw [hlen]; change 8 * i.val + 8 ≤ 40; omega) ?_
  change (ptsTo base dq (fe51Bytes fe) ∗ F) ⊢ _
  rw [fe51Bytes_slice fe i, ProofLib.V4.Tactics.val_decodeLE_w64]
  exact hCont

private def fe51Quad (ab0 : BitVec 64) (ZZ B A TT2d : Fe51) : SepProp :=
  ptsTo (ab0 + 208#64) .full (fe51Bytes ZZ) ∗
  ptsTo (ab0 + 128#64) .full (fe51Bytes B) ∗
  ptsTo (ab0 + 88#64) .full (fe51Bytes A) ∗
  ptsTo (ab0 + 168#64) .full (fe51Bytes TT2d)

private def quadLookup (ZZ B A TT2d : Fe51) (off : Nat) : Option (BitVec 64) :=
  match off with
  | 88 => some A.l0 | 96 => some A.l1 | 104 => some A.l2 | 112 => some A.l3 | 120 => some A.l4
  | 128 => some B.l0 | 136 => some B.l1 | 144 => some B.l2 | 152 => some B.l3 | 160 => some B.l4
  | 168 => some TT2d.l0 | 176 => some TT2d.l1 | 184 => some TT2d.l2 | 192 => some TT2d.l3 | 200 => some TT2d.l4
  | 208 => some ZZ.l0 | 216 => some ZZ.l1 | 224 => some ZZ.l2 | 232 => some ZZ.l3 | 240 => some ZZ.l4
  | _ => none

private class HasFe51Quad (P : SepProp) (ab0 : outParam (BitVec 64))
    (ZZ B A TT2d : outParam Fe51) where
  frame : SepProp
  eq : P = (fe51Quad ab0 ZZ B A TT2d ∗ frame)

private instance (ab0 : BitVec 64) (ZZ B A TT2d : Fe51) :
    HasFe51Quad (fe51Quad ab0 ZZ B A TT2d) ab0 ZZ B A TT2d where
  frame := emp
  eq := (AtomSep.sepConj_emp _).symm

private instance (P Q : SepProp) (ab0 : BitVec 64) (ZZ B A TT2d : Fe51)
    [h : HasFe51Quad P ab0 ZZ B A TT2d] :
    HasFe51Quad (P ∗ Q) ab0 ZZ B A TT2d where
  frame := h.frame ∗ Q
  eq := (congrArg (· ∗ Q) h.eq).trans (sepConj_assoc _ _ _)

private instance (priority := low) (P Q : SepProp) (ab0 : BitVec 64) (ZZ B A TT2d : Fe51)
    [h : HasFe51Quad Q ab0 ZZ B A TT2d] :
    HasFe51Quad (P ∗ Q) ab0 ZZ B A TT2d where
  frame := P ∗ h.frame
  eq := (congrArg (P ∗ ·) h.eq).trans
    ((sepConj_assoc _ _ _).symm.trans
      ((congrArg (· ∗ h.frame) (AtomSep.sepConj_comm P _)).trans (sepConj_assoc _ _ _)))

private theorem wpOps_load_fe51Quad
    {prog : MidProg} {ext : Arm64EnvCtx} {cfg : arm64V4Arch.CallCfg}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {addrVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {ZZ B A TT2d : Fe51} {off : Nat} {v : BitVec 64}
    [hQ : HasFe51Quad P (ab 0) ZZ B A TT2d]
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = ab 0 + BitVec.ofNat 64 off)
    (hVal : quadLookup ZZ B A TT2d off = some v)
    (hCont : P ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 v :: env) k) :
    P ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) (.load .w64 addrVar :: rest) env k := by
  rw [hQ.eq] at hCont ⊢
  have hStep {baseOff : Nat} {fe : Fe51} {F' : SepProp} (i : Fin 5)
      (hTo : fe51Quad (ab 0) ZZ B A TT2d ∗ hQ.frame ⊢ ptsTo (ab 0 + BitVec.ofNat 64 baseOff) .full (fe51Bytes fe) ∗ F')
      (hFrom : ptsTo (ab 0 + BitVec.ofNat 64 baseOff) .full (fe51Bytes fe) ∗ F' ⊢ fe51Quad (ab 0) ZZ B A TT2d ∗ hQ.frame)
      (hOff : off = baseOff + 8 * i.val) (hv : v = fe51Limb fe i) :
      (fe51Quad (ab 0) ZZ B A TT2d ∗ hQ.frame) ⊢
        ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg (fun o _ => onExit o))
          .erased ext cfg ab (fun o _ => onExit o) (.load .w64 addrVar :: rest) env k := by
    subst hv hOff
    refine Entails.trans hTo (wpOps_load_fe51_head i ?_ (Entails.trans hFrom hCont))
    rw [hAddr, ProofLib.Core.V5.bv64_add_ofNat]
  have hA (i : Fin 5) (hOff : off = 88 + 8 * i.val) (hv : v = fe51Limb A i) :=
    hStep (baseOff := 88) (fe := A)
      (F' := ptsTo (ab 0 + 208#64) .full (fe51Bytes ZZ) ∗ ptsTo (ab 0 + 128#64) .full (fe51Bytes B) ∗
             ptsTo (ab 0 + 168#64) .full (fe51Bytes TT2d) ∗ hQ.frame) i
      (by dsimp only [fe51Quad]; sep_perm) (by dsimp only [fe51Quad]; sep_perm) hOff hv
  have hB (i : Fin 5) (hOff : off = 128 + 8 * i.val) (hv : v = fe51Limb B i) :=
    hStep (baseOff := 128) (fe := B)
      (F' := ptsTo (ab 0 + 208#64) .full (fe51Bytes ZZ) ∗ ptsTo (ab 0 + 88#64) .full (fe51Bytes A) ∗
             ptsTo (ab 0 + 168#64) .full (fe51Bytes TT2d) ∗ hQ.frame) i
      (by dsimp only [fe51Quad]; sep_perm) (by dsimp only [fe51Quad]; sep_perm) hOff hv
  have hT (i : Fin 5) (hOff : off = 168 + 8 * i.val) (hv : v = fe51Limb TT2d i) :=
    hStep (baseOff := 168) (fe := TT2d)
      (F' := ptsTo (ab 0 + 208#64) .full (fe51Bytes ZZ) ∗ ptsTo (ab 0 + 128#64) .full (fe51Bytes B) ∗
             ptsTo (ab 0 + 88#64) .full (fe51Bytes A) ∗ hQ.frame) i
      (by dsimp only [fe51Quad]; sep_perm) (by dsimp only [fe51Quad]; sep_perm) hOff hv
  have hZ (i : Fin 5) (hOff : off = 208 + 8 * i.val) (hv : v = fe51Limb ZZ i) :=
    hStep (baseOff := 208) (fe := ZZ)
      (F' := ptsTo (ab 0 + 128#64) .full (fe51Bytes B) ∗ ptsTo (ab 0 + 88#64) .full (fe51Bytes A) ∗
             ptsTo (ab 0 + 168#64) .full (fe51Bytes TT2d) ∗ hQ.frame) i
      (by dsimp only [fe51Quad]; sep_perm) (by dsimp only [fe51Quad]; sep_perm) hOff hv
  unfold quadLookup at hVal
  split at hVal <;> cases hVal
  all_goals first
    | exact hA 0 rfl rfl | exact hA 1 rfl rfl | exact hA 2 rfl rfl | exact hA 3 rfl rfl | exact hA 4 rfl rfl
    | exact hB 0 rfl rfl | exact hB 1 rfl rfl | exact hB 2 rfl rfl | exact hB 3 rfl rfl | exact hB 4 rfl rfl
    | exact hT 0 rfl rfl | exact hT 1 rfl rfl | exact hT 2 rfl rfl | exact hT 3 rfl rfl | exact hT 4 rfl rfl
    | exact hZ 0 rfl rfl | exact hZ 1 rfl rfl | exact hZ 2 rfl rfl | exact hZ 3 rfl rfl | exact hZ 4 rfl rfl

private theorem uninit_join_ab256 (a : BitVec 64) :
    (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 40 ∗ ptsToUninit (a + 48#64) 40 ∗
     ptsToUninit (a + 88#64) 40 ∗ ptsToUninit (a + 128#64) 40 ∗ ptsToUninit (a + 168#64) 40 ∗
     ptsToUninit (a + 208#64) 40 ∗ ptsToUninit (a + 248#64) 8) ⊢ ptsToUninit a 256 := by
  refine Entails.of_eq ?_
  have h := AtomSep.ptsToUninit_split a 8 248 (by decide)
  rw [AtomSep.ptsToUninit_split (a + 8#64) 40 208 (by decide),
      AtomSep.ptsToUninit_split (a + 8#64 + 40#64) 40 168 (by decide),
      AtomSep.ptsToUninit_split (a + 8#64 + 40#64 + 40#64) 40 128 (by decide),
      AtomSep.ptsToUninit_split (a + 8#64 + 40#64 + 40#64 + 40#64) 40 88 (by decide),
      AtomSep.ptsToUninit_split (a + 8#64 + 40#64 + 40#64 + 40#64 + 40#64) 40 48 (by decide),
      AtomSep.ptsToUninit_split (a + 8#64 + 40#64 + 40#64 + 40#64 + 40#64 + 40#64) 40 8 (by decide)] at h
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
  exact h.symm

private def projNielsUnused (ab0 selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) : SepProp :=
  ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (projNiels51Bytes n) ∗
  ptsToUninit ab0 8 ∗ ptsTo (ab0 + 8#64) .full (fe51Bytes (fe51Add pt.X pt.Y)) ∗
  ptsTo (ab0 + 48#64) .full (fe51Bytes (fe51Sub pt.Y pt.X)) ∗ ptsToUninit (ab0 + 248#64) 8

private theorem finish_projNiels_post {op : EdPoint → EdPoint → EdPoint}
    {ab0 outPtr selfPtr otherPtr : BitVec 64}
    {dqSelf dqOther : Dfrac} {pt : Ed51Point} {n : ProjNiels51} {P Q : EdPoint}
    {ZZ B A TT2d : Fe51} {outC : Completed51Point}
    (hab256 : ab0.toNat + 256 ≤ 2 ^ 64)
    (hvalid : Completed51Valid outC (op P Q)) :
    (ptsTo outPtr .full (completed51Bytes outC) ∗
     fe51Quad ab0 ZZ B A TT2d ∗ projNielsUnused ab0 selfPtr otherPtr dqSelf dqOther pt n) ⊢
    |==> ((⌜ab0.toNat + 256 ≤ 2 ^ 64⌝ ∗ ptsToUninit ab0 256 ∗ emp) ∗
      ⌜([] : List Val) = []⌝ ∗
      (∃ₛ out : Completed51Point, ⌜Completed51Valid out (op P Q)⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (projNiels51Bytes n)) := by
  refine Entails.trans (by dsimp only [fe51Quad, projNielsUnused]; sep_perm :
    _ ⊢ ptsTo (ab0 + 8#64) .full (fe51Bytes (fe51Add pt.X pt.Y)) ∗
      ptsTo (ab0 + 48#64) .full (fe51Bytes (fe51Sub pt.Y pt.X)) ∗
      ptsTo (ab0 + 88#64) .full (fe51Bytes A) ∗ ptsTo (ab0 + 128#64) .full (fe51Bytes B) ∗
      ptsTo (ab0 + 168#64) .full (fe51Bytes TT2d) ∗ ptsTo (ab0 + 208#64) .full (fe51Bytes ZZ) ∗
      (ptsTo outPtr .full (completed51Bytes outC) ∗
       ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (projNiels51Bytes n) ∗
       ptsToUninit ab0 8 ∗ ptsToUninit (ab0 + 248#64) 8)) ?_
  have hRec :=
    ProofLib.Core.V5.bupd_pair (L := AtomSep.IPM.instIpmLogicAtomSep) (fe51_reclaim (ab0 + 8#64) (fe51Add pt.X pt.Y))
      (ProofLib.Core.V5.bupd_pair (L := AtomSep.IPM.instIpmLogicAtomSep) (fe51_reclaim (ab0 + 48#64) (fe51Sub pt.Y pt.X))
        (ProofLib.Core.V5.bupd_pair (L := AtomSep.IPM.instIpmLogicAtomSep) (fe51_reclaim (ab0 + 88#64) A)
          (ProofLib.Core.V5.bupd_pair (L := AtomSep.IPM.instIpmLogicAtomSep) (fe51_reclaim (ab0 + 128#64) B)
            (ProofLib.Core.V5.bupd_pair (L := AtomSep.IPM.instIpmLogicAtomSep) (fe51_reclaim (ab0 + 168#64) TT2d)
              (ProofLib.Core.V5.bupd_pair (L := AtomSep.IPM.instIpmLogicAtomSep) (fe51_reclaim (ab0 + 208#64) ZZ)
                (AtomSep.bupd_intro (ptsTo outPtr .full (completed51Bytes outC) ∗
                  ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (projNiels51Bytes n) ∗
                  ptsToUninit ab0 8 ∗ ptsToUninit (ab0 + 248#64) 8)))))))
  refine Entails.trans hRec (AtomSep.bupd_mono ?_)
  change (ptsToUninit (ab0 + 8#64) 40 ∗ ptsToUninit (ab0 + 48#64) 40 ∗
    ptsToUninit (ab0 + 88#64) 40 ∗ ptsToUninit (ab0 + 128#64) 40 ∗
    ptsToUninit (ab0 + 168#64) 40 ∗ ptsToUninit (ab0 + 208#64) 40 ∗ _) ⊢ _
  sep_apply (uninit_join_ab256 ab0)
  have hex : ptsTo outPtr .full (completed51Bytes outC) ⊢
      (∃ₛ out : Completed51Point, ⌜Completed51Valid out (op P Q)⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) :=
    Entails.trans (AtomSep.pure_sepConj_intro_left hvalid Entails.rfl)
      (AtomSep.sepExists_intro (fun out => ⌜Completed51Valid out (op P Q)⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) outC)
  sep_apply hex
  have halloc : ptsToUninit ab0 256 ⊢ (⌜ab0.toNat + 256 ≤ 2 ^ 64⌝ ∗ ptsToUninit ab0 256 ∗ emp) :=
    AtomSep.pure_sepConj_intro_left hab256 (Entails.of_eq (AtomSep.sepConj_emp _).symm)
  sep_apply halloc
  refine Entails.trans (AtomSep.pure_sepConj_intro_left (rfl : ([] : List Val) = []) Entails.rfl) ?_
  sep_perm

/-! ## 2. ProofLib V5 External `fe51Mul` Environment & Projective Niels Spec -/

private def fe51MulV4Spec (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51) :
    V4CallSpec SepProp :=
  mkV4SretSpec 1 2
    (fun sret xs =>
      ⌜sret = dst ∧ xs = [pA, pB] ∧ Fe51Wide a ∧ Fe51Wide b ∧
        dst.toNat + 40 ≤ 2 ^ 64 ∧ pA.toNat + 40 ≤ 2 ^ 64 ∧ pB.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst 40 ∗ ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b))
    (fun _ _ =>
      (∃ₛ out : Fe51, ⌜Fe51Tight out ∧ fe51ToFp out = VerifiedLibraries.Common.fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗
        ptsTo dst .full (fe51Bytes out)) ∗
      ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b))

private def projNielsExt (pl : LinkPlacement) (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) :
    Arm64EnvCtx :=
  { symAddr := fun s => if s == 0 then pl.symAddr fe51MulSym else pl.atomAddr atom.id
    callConvs := ccTable
    calls := fun s cc spec =>
      s = 0 ∧ cc = 1 ∧ ∃ dst pA pB dA dB a b, spec = fe51MulV4Spec dst pA pB dA dB a b
    callsInd := fun _ _ _ => False }

private def projNielsStackOf : ProofLib.V4.SymId → Nat :=
  fun s => if s == 0 then 224 else 576

private def projNielsV4Spec (op : EdPoint → EdPoint → EdPoint)
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint) : V4CallSpec SepProp :=
  { cc := 0
    pre := fun args =>
      ⌜args = [.int .w64 outPtr, .int .w64 selfPtr, .int .w64 otherPtr] ∧
        Ed51Valid pt P ∧ ProjNiels51Valid n Q ∧
        outPtr.toNat + 160 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64 ∧ otherPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (projNiels51Bytes n)
    post := fun _ rets =>
      ⌜rets = []⌝ ∗
      (∃ₛ out : Completed51Point, ⌜Completed51Valid out (op P Q)⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (projNiels51Bytes n) }

private theorem projNielsExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {ccTable : CallConvTable Arm64Loc}
    (hCc1 : ccTable.lookup 1 = some (ProofLib.Arm64.V4.aapcs64Sret 2))
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    Arm64ExtSound onExit ctx (projNielsExt pl atom ccTable) projNielsStackOf .sysv := by
  intro s cId c sig sp ⟨hs, hcc, dst, pA, pB, dA, dB, a, b, hsp⟩ hLookup hSig
  subst hs hcc hsp
  have hcEq : c = ProofLib.Arm64.V4.aapcs64Sret 2 := by
    have : some c = some (ProofLib.Arm64.V4.aapcs64Sret 2) := hLookup.symm.trans hCc1
    exact Option.some.inj this
  subst hcEq
  refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
    (hMul dst pA pB dA dB a b)
  all_goals dsimp only [fe51MulV4Spec, mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
    ProofLib.Arm64.V4.Bridges.matchGprList, ProofLib.Arm64.V4.aapcs64Sret,
    ProofLib.Arm64.V4.aapcs64CallConv, ProofLib.Arm64.V4.mkArm64CallConv,
    ProofLib.Arm64.V4.aapcs64GprLocs, ProofLib.Arm64.V4.aapcs64VecLocs,
    readCallConvArgs, readCallConvRets, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs,
    List.map, List.append, List.reverse, List.reverseAux, fe51MulSpec]
  · refine AtomSep.pure_sepConj_elim_left fun ⟨h8, hxs, rest⟩ => ?_
    injection hxs with h0 hxs'; injection hxs' with h1 _
    exact AtomSep.pure_sepConj_intro_left ⟨h8, h0, h1, rest⟩ Entails.rfl
  · exact Entails.rfl

private theorem wpProgOps_call_fe51Mul
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {atom : CodeAtom}
    {ccTable : CallConvTable Arm64Loc} {P : MidProg} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {Pre F : SepProp} {dst pA pB : BitVec 64} (dA dB : Dfrac) {a b : Fe51}
    (hNone : P.fns 0 = none)
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 pA, .int .w64 pB, .int .w64 dst])
    (ha : Fe51Wide a) (hb : Fe51Wide b)
    (hd : dst.toNat + 40 ≤ 2 ^ 64) (hpA : pA.toNat + 40 ≤ 2 ^ 64) (hpB : pB.toNat + 40 ≤ 2 ^ 64)
    (hPre : Pre ⊢ ptsToUninit dst 40 ∗ ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b) ∗ F)
    (hCont : ∀ out : Fe51, Fe51Tight out →
      fe51ToFp out = VerifiedLibraries.Common.fpMul (fe51ToFp a) (fe51ToFp b) →
      (ptsTo dst .full (fe51Bytes out) ∗ ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b) ∗ F) ⊢
        ProofLib.V4.wpOps
          (ProofLib.Core.V5.progArch arm64V4Arch .erased P (projNielsExt pl atom ccTable) cfg (fun o _ => onExit o))
          .erased (projNielsExt pl atom ccTable) cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ ProofLib.V4.wpOps
      (ProofLib.Core.V5.progArch arm64V4Arch .erased P (projNielsExt pl atom ccTable) cfg (fun o _ => onExit o))
      .erased (projNielsExt pl atom ccTable) cfg ab (fun o _ => onExit o) (.call 0 1 argVars :: rest) env k := by
  refine wpProgOps_call_ext_sret (sretPtr := dst) (xs := [pA, pB]) (F := F)
    hNone ⟨rfl, rfl, dst, pA, pB, dA, dB, a, b, rfl⟩ hArgs rfl ?_ ?_
  · refine Entails.trans (AtomSep.pure_sepConj_intro_left
      (φ := dst = dst ∧ [pA, pB] = [pA, pB] ∧ Fe51Wide a ∧ Fe51Wide b ∧
        dst.toNat + 40 ≤ 2 ^ 64 ∧ pA.toNat + 40 ≤ 2 ^ 64 ∧ pB.toNat + 40 ≤ 2 ^ 64)
      ⟨rfl, rfl, ha, hb, hd, hpA, hpB⟩ hPre) (by sep_perm)
  · refine Entails.trans (by sep_perm) ?_
    refine ProofLib.Core.V5.entails_unpack_exists_left (L := AtomSep.IPM.instIpmLogicAtomSep) fun out => ?_
    change ((⌜_⌝ ∗ ptsTo dst .full (fe51Bytes out)) ∗ _) ⊢ _
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨ht, hfp⟩ => ?_
    exact Entails.trans (by sep_perm) (hCont out ht hfp)

/-! ## 3. Shared V5 Bridge & `<&EdwardsPoint as Add/Sub<&ProjectiveNielsPoint>>` -/

private theorem projNiels_v5_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctxMul : SepProp} [SepPersistent ctxMul]
    {atom : CodeAtom} {fn : V4Fn} {cc : CallConv Arm64Loc}
    {ccTable : CallConvTable Arm64Loc} {abPred : (ProofLib.V4.AllocaId → BitVec 64) → Prop}
    (op : EdPoint → EdPoint → EdPoint)
    {outPtr selfPtr otherPtr : BitVec 64} {dqSelf dqOther : Dfrac}
    {pt : Ed51Point} {n : ProjNiels51} {P Q : EdPoint}
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hcc : cc = c25519EdAddProjNiels_cc)
    (hcc0 : ccTable.lookup 0 = some cc)
    (hcc1 : ccTable.lookup 1 = some (ProofLib.Arm64.V4.aapcs64Sret 2))
    (hAlloca : fn.allocas = [{ size := 256, align := 16 }])
    (hLower : ∀ envCtx : Arm64EnvCtx,
      envCtx.symAddr = (projNielsExt pl atom ccTable).symAddr →
      envCtx.callsInd = (projNielsExt pl atom ccTable).callsInd →
      envCtx.callConvs = (projNielsExt pl atom ccTable).callConvs →
      (∀ (s : ProofLib.V4.SymId) (cId : ProofLib.V4.CallConvId) (c : CallConv Arm64Loc)
          (sig : AtomSep.ABI.V2.CallSig) (sp : V4CallSpec SepProp),
        (projNielsExt pl atom ccTable).callConvs.lookup cId = some c →
        callConvToCallSig? c (projNielsStackOf s) .sysv = some sig →
        envCtx.calls s cId sp →
        (CodeAtomLoaded atom pl ∗ ctxMul) ⊢
          AtomSep.ABI.V2.FnSpecAt onExit ((projNielsExt pl atom ccTable).symAddr s)
            (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl ∗ ctxMul)
        envCtx cc 576 .sysv abPred fn)
    (hBody : ∀ (prog : MidProg) (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp),
      prog.fns 0 = none →
      Ed51Valid pt P → ProjNiels51Valid n Q →
      outPtr.toNat + 160 ≤ 2 ^ 64 → selfPtr.toNat + 160 ≤ 2 ^ 64 → otherPtr.toNat + 160 ≤ 2 ^ 64 →
      (ab 0).toNat + 256 ≤ 2 ^ 64 →
      (post [] = |==> ((⌜(ab 0).toNat + 256 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 256 ∗ emp) ∗
        ⌜([] : List Val) = []⌝ ∗
        (∃ₛ out : Completed51Point, ⌜Completed51Valid out (op P Q)⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗
        ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (projNiels51Bytes n))) →
      (ptsToUninit outPtr 160 ∗
       ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (projNiels51Bytes n) ∗
       ptsToUninit (ab 0) 256 ∗ emp) ⊢
      ProofLib.V4.wpFnTerm
        (ProofLib.Core.V5.progArch arm64V4Arch .erased prog (projNielsExt pl atom ccTable) {} (fun o _ => onExit o))
        .erased (projNielsExt pl atom ccTable) {} fn ab post post (fun o _ => onExit o)
        [.int .w64 outPtr, .int .w64 selfPtr, .int .w64 otherPtr]) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl ∗ ctxMul)
      { stackNeed := 576
        pre := fun rb =>
          ⌜rb.x8 = outPtr ∧ rb.x0 = selfPtr ∧ rb.x1 = otherPtr ∧
            Ed51Valid pt P ∧ ProjNiels51Valid n Q ∧
            outPtr.toNat + 160 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64 ∧ otherPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
          ptsToUninit outPtr 160 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (projNiels51Bytes n)
        post := fun _ _ =>
          (∃ₛ out : Completed51Point, ⌜Completed51Valid out (op P Q)⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗
          ptsTo selfPtr dqSelf (ed51Bytes pt) ∗ ptsTo otherPtr dqOther (projNiels51Bytes n) } := by
  let ctx := CodeAtomLoaded atom pl ∗ ctxMul
  let ext := projNielsExt pl atom ccTable
  have hExt : Arm64ExtSound onExit ctx ext projNielsStackOf .sysv :=
    projNielsExtSound hcc1 fun dst pA pB dA dB a b =>
      AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hMul dst pA pB dA dB a b)
  have hLinked := arm64ProgLinked_add (arm64ProgLinked_empty hExt)
    (sym := 1)
    (mf := { fn := fn, cc := 0, abPred := abPred })
    (cc := cc) hcc0 hLower
  have hOk := abiCallOk_of_wpProgCall hLinked (tp := 0#64) (sym := 1) (ccId := 0) (cc := cc)
    (spec := projNielsV4Spec op outPtr selfPtr otherPtr dqSelf dqOther pt n P Q)
    hcc0 (sig := _) (by rw [hcc]; rfl) fun args => by
      dsimp only [projNielsV4Spec]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hargs, hpt, hn, hout_bnd, hself_bnd, hother_bnd⟩ => ?_
      subst hargs
      prog_inline
      intro ab _
      have halloc_eq :
          ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep fn.allocas ab =
            (⌜(ab 0).toNat + 256 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 256 ∗ emp) := by
        rw [hAlloca]; rfl
      refine Entails.trans (Entails.of_eq (by rw [AtomSep.sepConj_comm, halloc_eq, sepConj_assoc])) ?_
      refine AtomSep.pure_sepConj_elim_left fun hab256 => ?_
      refine Entails.trans (by sep_perm)
        (hBody _ ab _ rfl hpt hn hout_bnd hself_bnd hother_bnd hab256 (by dsimp only; rw [halloc_eq]))
  refine hOk.conseq (Nat.le_refl 576) (fun rb => ?_) (fun rb rb' => ?_)
  · subst hcc
    dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, projNielsV4Spec,
      readCallConvArgs, c25519EdAddProjNiels_cc, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs, List.map]
    refine AtomSep.pure_sepConj_elim_left fun ⟨h8, h0, h1, rest⟩ => ?_
    exact AtomSep.pure_sepConj_intro_left ⟨by subst h8 h0 h1; rfl, rest⟩ Entails.rfl
  · subst hcc
    dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, projNielsV4Spec,
      readCallConvArgs, readCallConvRets, c25519EdAddProjNiels_cc, List.map]
    exact sepConj_elim_right _ _

theorem ed_add_proj_niels_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hven : ∀ off ∈ edProjNielsCallOffsets,
      pl.veneerAt
        rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom.id)
      (CodeAtomLoaded
        rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom
        pl ∗ ctxMul)
      (edAddProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
  have hvenL : (CodeAtomLoaded addProjAtom pl ∗ ctxMul) ⊢ AtomVeneersLoaded addProjAtom pl :=
    atomVeneersLoaded_of_offsets edProjNielsCallOffsets (by decide) hven
  refine projNiels_v5_ok (atom := addProjAtom) (fn := c25519EdAddProjNiels_l2)
    (cc := c25519EdAddProjNiels_cc) (ccTable := c25519EdAddProjNiels_ccTable)
    (abPred := FrameChunksAbLayout c25519EdAddProjNiels_hints.frameSize c25519EdAddProjNiels_hints.chunks)
    edAdd hMul rfl rfl rfl rfl (fun envCtx _ _ _ hCalls => by
      refine c25519EdAddProjNiels_lowerSoundWith onExit pl _ envCtx 224 (fun _ => 224)
        (sepConj_elim_left _ _) hvenL (by intro _ _; exact Nat.le_refl _) ?_
      intro desc calleeCc sig spec hmem hccL hsig hcall
      simp only [c25519EdAddProjNiels_hints, List.mem_singleton] at hmem
      subst hmem; dsimp only at hccL hsig hcall ⊢
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, projNielsExt, fe51MulSym] using
        hCalls 0 1 calleeCc sig spec hccL hsig hcall)
    fun prog ab post hP0 hpt hn hout_bnd hself_bnd hother_bnd hab256 hpost_eq => ?_
  sep_apply (Entails.of_eq (ed51_split_xy_zt selfPtr dqSelf pt))
  sep_apply (Entails.of_eq (ptsTo_projNiels51Bytes_eq otherPtr dqOther n))
  prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 40, 40, 40, 40, 8]
  prog_enter; prog_steps_block
  have hadd := fe51_join_off (ab 0) 8 (fe51Add pt.X pt.Y)
  have hsub := fe51_join_off (ab 0) 48 (fe51Sub pt.Y pt.X)
  conv at hadd => lhs; dsimp only [fe51Add]
  conv at hsub => lhs; dsimp only [fe51Sub, Field51Base.fe51WeakReduce]
  simp only [lit_bias16_0, lit_bias16_k, lit_mask51, bv64_sub_add_eq, bv64_zext32_trunc32_shr51]
  sep_apply hadd; sep_apply hsub
  -- Call 1: A = (X + Y) * n.Y_plus_X -> ab 0 + 88
  refine wpProgOps_call_fe51Mul .full dqOther hP0 rfl
    (fe51Add_wide_of_tight hpt.1.1 hpt.1.2.1).1 (EdwardsDefs.Fe51Med.toWide hn.1.1)
    (ptr_off_bnd 88 hab256) (ptr_off_bnd 8 hab256) (by simpa using ptr_off_bnd 0 hother_bnd)
    (by sep_frame; exact Entails.rfl) fun A hAt hAfp => ?_
  prog_steps_block
  -- Call 2: B = (Y - X) * n.Y_minus_X -> ab 0 + 128
  refine wpProgOps_call_fe51Mul .full dqOther hP0 rfl
    (fe51Sub_props hpt.1.2.1.toWide hpt.1.1.toWide).1.toWide (EdwardsDefs.Fe51Med.toWide hn.1.2.1)
    (ptr_off_bnd 128 hab256) (ptr_off_bnd 48 hab256) (ptr_off_bnd 40 hother_bnd)
    (by sep_frame; exact Entails.rfl) fun B hBt hBfp => ?_
  prog_steps_block; prog_enter
  -- Call 3: TT2d = self.T * n.T2d -> ab 0 + 168
  refine wpProgOps_call_fe51Mul dqSelf dqOther hP0 rfl
    hpt.1.2.2.2.toWide hn.1.2.2.2.toWide
    (ptr_off_bnd 168 hab256) (ptr_off_bnd 120 hself_bnd) (ptr_off_bnd 120 hother_bnd)
    (by sep_frame; exact Entails.rfl) fun TT2d hTT2dt hTT2dfp => ?_
  prog_steps_block
  -- Call 4: ZZ = self.Z * n.Z -> ab 0 + 208
  refine wpProgOps_call_fe51Mul dqSelf dqOther hP0 rfl
    hpt.1.2.2.1.toWide hn.1.2.2.1.toWide
    (ptr_off_bnd 208 hab256) (ptr_off_bnd 80 hself_bnd) (ptr_off_bnd 80 hother_bnd)
    (by sep_frame; exact Entails.rfl) fun ZZ hZZt hZZfp => ?_
  sep_apply (Entails.of_eq (ed51_split_xy_zt selfPtr dqSelf pt).symm)
  sep_apply (Entails.of_eq (ptsTo_projNiels51Bytes_eq otherPtr dqOther n).symm)
  refine Entails.trans (by dsimp only [fe51Quad, projNielsUnused]; sep_perm :
    _ ⊢ fe51Quad (ab 0) ZZ B A TT2d ∗
      (ptsToUninit outPtr 160 ∗ projNielsUnused (ab 0) selfPtr otherPtr dqSelf dqOther pt n)) ?_
  prog_alloca_split outPtr into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
  repeat first | prog_pure_n 64 | (refine wpOps_load_fe51Quad rfl rfl ?_) | prog_store | prog_term | prog_enter
  let outC : Completed51Point := ⟨fe51Sub A B, fe51Add B A, fe51Add TT2d (fe51Double ZZ), fe51Sub (fe51Double ZZ) TT2d⟩
  have hout := ptsTo_completed51_encodeLE_u64x20 outPtr outC
  conv at hout => lhs; dsimp only [outC, fe51Add, fe51Sub, Field51Base.fe51WeakReduce, fe51Double]
  simp only [lit_mask51, bv64_sub_add_eq, bv64_zext32_trunc32_shr51]
  sep_apply hout
  have houtValid : Completed51Valid outC (edAdd P Q) := by
    dsimp only [outC]; rw [fe51Add_comm TT2d _]
    exact edAddProjNiels_completed_valid hpt hn hAt hBt hTT2dt hZZt hAfp hBfp hTT2dfp hZZfp
  rw [hpost_eq]; exact finish_projNiels_post hab256 houtValid

theorem ed_sub_proj_niels_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hven : ∀ off ∈ edProjNielsCallOffsets,
      pl.veneerAt
        rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom.id)
      (CodeAtomLoaded
        rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom
        pl ∗ ctxMul)
      (edSubProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
  have hvenL : (CodeAtomLoaded subProjAtom pl ∗ ctxMul) ⊢ AtomVeneersLoaded subProjAtom pl :=
    atomVeneersLoaded_of_offsets edProjNielsCallOffsets (by decide) hven
  refine projNiels_v5_ok (atom := subProjAtom) (fn := c25519EdSubProjNiels_l2)
    (cc := c25519EdSubProjNiels_cc) (ccTable := c25519EdSubProjNiels_ccTable)
    (abPred := FrameChunksAbLayout c25519EdSubProjNiels_hints.frameSize c25519EdSubProjNiels_hints.chunks)
    edSub hMul rfl rfl rfl rfl (fun envCtx _ _ _ hCalls => by
      refine c25519EdSubProjNiels_lowerSoundWith onExit pl _ envCtx 224 (fun _ => 224)
        (sepConj_elim_left _ _) hvenL (by intro _ _; exact Nat.le_refl _) ?_
      intro desc calleeCc sig spec hmem hccL hsig hcall
      simp only [c25519EdSubProjNiels_hints, List.mem_singleton] at hmem
      subst hmem; dsimp only at hccL hsig hcall ⊢
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, projNielsExt, fe51MulSym] using
        hCalls 0 1 calleeCc sig spec hccL hsig hcall)
    fun prog ab post hP0 hpt hn hout_bnd hself_bnd hother_bnd hab256 hpost_eq => ?_
  sep_apply (Entails.of_eq (ed51_split_xy_zt selfPtr dqSelf pt))
  sep_apply (Entails.of_eq (ptsTo_projNiels51Bytes_eq otherPtr dqOther n))
  prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 40, 40, 40, 40, 8]
  prog_enter; prog_steps_block
  have hadd := fe51_join_off (ab 0) 8 (fe51Add pt.X pt.Y)
  have hsub := fe51_join_off (ab 0) 48 (fe51Sub pt.Y pt.X)
  conv at hadd => lhs; dsimp only [fe51Add]
  conv at hsub => lhs; dsimp only [fe51Sub, Field51Base.fe51WeakReduce]
  simp only [lit_bias16_0, lit_bias16_k, lit_mask51, bv64_sub_add_eq, bv64_zext32_trunc32_shr51]
  sep_apply hadd; sep_apply hsub
  -- Call 1: PM = (X + Y) * n.Y_minus_X -> ab 0 + 88
  refine wpProgOps_call_fe51Mul .full dqOther hP0 rfl
    (fe51Add_wide_of_tight hpt.1.1 hpt.1.2.1).1 (EdwardsDefs.Fe51Med.toWide hn.1.2.1)
    (ptr_off_bnd 88 hab256) (ptr_off_bnd 8 hab256) (ptr_off_bnd 40 hother_bnd)
    (by sep_frame; exact Entails.rfl) fun PM hPMt hPMfp => ?_
  prog_steps_block
  -- Call 2: MP = (Y - X) * n.Y_plus_X -> ab 0 + 128
  refine wpProgOps_call_fe51Mul .full dqOther hP0 rfl
    (fe51Sub_props hpt.1.2.1.toWide hpt.1.1.toWide).1.toWide (EdwardsDefs.Fe51Med.toWide hn.1.1)
    (ptr_off_bnd 128 hab256) (ptr_off_bnd 48 hab256) (by simpa using ptr_off_bnd 0 hother_bnd)
    (by sep_frame; exact Entails.rfl) fun MP hMPt hMPfp => ?_
  prog_steps_block; prog_enter
  -- Call 3: TT2d = self.T * n.T2d -> ab 0 + 168
  refine wpProgOps_call_fe51Mul dqSelf dqOther hP0 rfl
    hpt.1.2.2.2.toWide hn.1.2.2.2.toWide
    (ptr_off_bnd 168 hab256) (ptr_off_bnd 120 hself_bnd) (ptr_off_bnd 120 hother_bnd)
    (by sep_frame; exact Entails.rfl) fun TT2d hTT2dt hTT2dfp => ?_
  prog_steps_block
  -- Call 4: ZZ = self.Z * n.Z -> ab 0 + 208
  refine wpProgOps_call_fe51Mul dqSelf dqOther hP0 rfl
    hpt.1.2.2.1.toWide hn.1.2.2.1.toWide
    (ptr_off_bnd 208 hab256) (ptr_off_bnd 80 hself_bnd) (ptr_off_bnd 80 hother_bnd)
    (by sep_frame; exact Entails.rfl) fun ZZ hZZt hZZfp => ?_
  sep_apply (Entails.of_eq (ed51_split_xy_zt selfPtr dqSelf pt).symm)
  sep_apply (Entails.of_eq (ptsTo_projNiels51Bytes_eq otherPtr dqOther n).symm)
  refine Entails.trans (by dsimp only [fe51Quad, projNielsUnused]; sep_perm :
    _ ⊢ fe51Quad (ab 0) ZZ MP PM TT2d ∗
      (ptsToUninit outPtr 160 ∗ projNielsUnused (ab 0) selfPtr otherPtr dqSelf dqOther pt n)) ?_
  prog_alloca_split outPtr into [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
  repeat first | prog_pure_n 64 | (refine wpOps_load_fe51Quad rfl rfl ?_) | prog_store | prog_term | prog_enter
  let outC : Completed51Point := ⟨fe51Sub PM MP, fe51Add MP PM, fe51Sub (fe51Double ZZ) TT2d, fe51Add TT2d (fe51Double ZZ)⟩
  have hout := ptsTo_completed51_encodeLE_u64x20 outPtr outC
  conv at hout => lhs; dsimp only [outC, fe51Add, fe51Sub, Field51Base.fe51WeakReduce, fe51Double]
  simp only [lit_mask51, bv64_sub_add_eq, bv64_zext32_trunc32_shr51]
  sep_apply hout
  have houtValid : Completed51Valid outC (edSub P Q) := by
    dsimp only [outC]; rw [fe51Add_comm TT2d _]
    exact edSubProjNiels_completed_valid hpt hn hPMt hMPt hTT2dt hZZt hPMfp hMPfp hTT2dfp hZZfp
  rw [hpost_eq]; exact finish_projNiels_post hab256 houtValid

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd
