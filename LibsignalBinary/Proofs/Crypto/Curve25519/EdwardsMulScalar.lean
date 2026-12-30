/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import GeneratedLean.VDec.C25519V5EdMulScalarDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import ProofLib.Arm64.V5

/-!
# Verification of `EdwardsPoint * Scalar` (`EdwardsMulScalar`)

Proves `0-sorry` `AbiCallOk` contract `edwards_mul_scalar_atom_ok` (`LibsignalBinary`)
for `<&EdwardsPoint as Mul<&Scalar>>::mul` via ProofLib V5 (`MidProg` `wpProgCall`
over `GeneratedLean.VDec.C25519V5EdMulScalarDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalar

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp
  ptsTo ptsToU64 ptsToUninit sepConj_mono sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Common (EdPoint edZero edAdd edSmul edOnCurve leBytesToNat fpMul)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (Fe51 Fe51Wide Fe51Tight fe51ToFp fe51Bytes fe51One fe51MulSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid Proj51Point proj51Bytes Proj51Valid
  Completed51Point completed51Bytes Completed51Valid
  ProjNiels51 projNiels51Bytes ProjNiels51Valid fe51EdZero fe51EdZero_valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSpec edAddProjNielsSpec projLookupSelectSpec projLookupFromSpec
  edwardsMulScalarSpec edSignedSmul projNielsTableBytes ProjNielsTable8
  projDoubleSym edAddProjNielsSym projLookupFromSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode (
  scalarAsRadix16 scalarAsRadix16_props radix16Eval
  byte31_lt_128_of_leBytesToNat_lt_two_pow_255
  scalarAsRadix16Spec scalar_as_radix_16_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  edZSmul edZSmul_eq_edSmul edZSmul_double edZSmul_add edSignedSmul_eq_edZSmul
  completed51_as_proj51_valid completed51_as_ed51_valid
  ptsTo_proj51_fields ptsTo_ed51_fields ptsTo_completed51_fields
  fe51Bytes_ptsTo16_eq ptsTo_ed51_fe51EdZero_16 bupd_uninit
  ptsTo_bytes_split_at roDataAtomLoaded_ptsTo_bounds lanon_0Atom_bytes_eq
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (edAdd_comm edAdd_edZero)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
  rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
)
open GeneratedLean.VDec.C25519V5EdMulScalarDecomp (
  edwardsMulScalar_cc edwardsMulScalar_ccEntries edwardsMulScalar_ccTable edwardsMulScalar_hints
  edwardsMulScalar_l2 edwardsMulScalar_lowerSoundWith
)
open ProofLib.V4 (SymId CallConvId Val Op V4CallSpec envGetList wpOps)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout arm64V4Arch)
open ProofLib.Core.V5 (MidProg MidBlockCtx wpProgOps_call_ext_bupd)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_ctx v4SpecExact fnSpecAt_v4SpecExact_of_abiCallOk
)

/-- Call-site byte offsets in `<&EdwardsPoint as Mul<&Scalar>>::mul`. -/
@[expose] def mulScalarCallOffsets : List Nat :=
  [0x2c, 0x3c, 0x90, 0xa4, 0xb8, 0xc8, 0xd8, 0x118, 0x128, 0x138, 0x148, 0x188,
   0x198, 0x1a8, 0x1b8, 0x1f8, 0x208, 0x218, 0x228, 0x268, 0x278, 0x288, 0x298, 0x2a8,
   0x2f4, 0x304, 0x320, 0x330, 0x340, 0x350]

private abbrev mulScalarAtom :=
  rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom

private theorem mulScalar_relocs_mem :
    ∀ r ∈ mulScalarAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ mulScalarCallOffsets := by decide

private abbrev regsOf (ccId : CallConvId) (args : List (BitVec 64)) : AtomSep.MachineRegs :=
  match ccId, args with
  | 1, [a0, a8] => { ({} : AtomSep.MachineRegs) with x0 := a0, x8 := a8 }
  | 2, [a0, a1] => { ({} : AtomSep.MachineRegs) with x0 := a0, x1 := a1 }
  | 3, [a0, a1, a2] => { ({} : AtomSep.MachineRegs) with x0 := a0, x1 := a1, x2 := a2 }
  | 4, [a0, a1, a8] => { ({} : AtomSep.MachineRegs) with x0 := a0, x1 := a1, x8 := a8 }
  | _, _ => {}

private abbrev abiToV4 (ccId : CallConvId) (args : List (BitVec 64)) (abi : AbiSpec) :
    V4CallSpec SepProp :=
  v4SpecExact ccId (args.map (Val.int .w64)) (abi.pre (regsOf ccId args))
    (fun rets => ⌜rets = []⌝ ∗ abi.post {} {})

private abbrev mulScalarSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr projLookupFromSym
  | 1 => pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom.id
  | 2 => pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id
  | 3 => pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id
  | 4 => pl.symAddr edAddProjNielsSym
  | 5 => pl.symAddr fe51MulSym
  | 6 => pl.symAddr projDoubleSym
  | 7 => pl.atomAddr mulScalarAtom.id
  | _ => 0#64

private def mulScalarStackOf : SymId → Nat
  | 7 => edwardsMulScalar_hints.frameSize + 2480
  | _ => 2480

private def mulScalarExt (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := mulScalarSymAddr pl
  callConvs := edwardsMulScalar_ccTable
  callsInd := fun _ _ _ => False
  calls := fun sym cc sp =>
    (sym = 0 ∧ cc = 1 ∧ ∃ dst src dIn p Q, sp = abiToV4 1 [src, dst] (projLookupFromSpec dst src dIn p Q)) ∨
    (sym = 1 ∧ cc = 2 ∧ ∃ dst src dIn bs, sp = abiToV4 2 [dst, src] (scalarAsRadix16Spec dst src dIn bs)) ∨
    (sym = 3 ∧ cc = 3 ∧ ∃ dst tPtr dTab tab Q d d64, sp = abiToV4 3 [dst, tPtr, d64] (projLookupSelectSpec dst tPtr dTab tab Q d)) ∨
    (sym = 4 ∧ cc = 4 ∧ ∃ dst sPtr oPtr dS dO p n Q R, sp = abiToV4 4 [sPtr, oPtr, dst] (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R)) ∨
    (sym = 5 ∧ cc = 4 ∧ ∃ dst pA pB dA dB a b, sp = abiToV4 4 [pA, pB, dst] (fe51MulSpec dst pA pB dA dB a b)) ∨
    (sym = 6 ∧ cc = 1 ∧ ∃ dst src dIn p Q, sp = abiToV4 1 [src, dst] (projDoubleSpec dst src dIn p Q))

private def mulScalarProg : MidProg :=
  MidProg.add MidProg.empty 7 {
    fn := edwardsMulScalar_l2, cc := 0
    abPred := FrameChunksAbLayout edwardsMulScalar_hints.frameSize edwardsMulScalar_hints.chunks
  }

private theorem ext_void {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {c : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc}
    {sig : AtomSep.ABI.V2.CallSig} {ccId : CallConvId} {abi : AbiSpec} {args : List (BitVec 64)}
    (hS : ProofLib.Arm64.V4.callConvToCallSig? c 2480 .sysv = some sig)
    (hR : ∀ rb', ProofLib.Arm64.V4.readCallConvRets c rb' = [])
    (hO : AbiCallOk onExit entry ctx abi .sysv) (hSt : abi.stackNeed ≤ 2480)
    (hP : ∀ rb, ProofLib.Arm64.V4.readCallConvArgs c rb = args.map (Val.int .w64) →
      abi.pre (regsOf ccId args) ⊢ abi.pre rb)
    (hQ : ∀ rb rb', abi.post rb rb' ⊢ abi.post {} {}) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit entry
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (abiToV4 ccId args abi)) :=
  fnSpecAt_v4SpecExact_of_abiCallOk hS hSt hO hP fun rb rb' =>
    AtomSep.pure_sepConj_intro_left (hR rb') (hQ rb rb')

local macro "ms_ext_case" hS:ident "," ok:term : tactic =>
  `(tactic|
    exact ext_void $hS (fun _ => rfl) $ok
      (by dsimp [projLookupFromSpec, scalarAsRadix16Spec, projLookupSelectSpec,
        edAddProjNielsSpec, fe51MulSpec, projDoubleSpec]; decide)
      (fun rb hrb => by
        simp only [ProofLib.Arm64.V4.readCallConvArgs, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs,
          AtomSep.MachineRegs.readGpr, BitVec.toNat_ofNat, List.map, List.cons.injEq, Val.int.injEq,
          heq_eq_eq, true_and, and_true] at hrb
        dsimp only [projLookupFromSpec, scalarAsRadix16Spec, projLookupSelectSpec,
          edAddProjNielsSpec, fe51MulSpec, projDoubleSpec, regsOf]
        simp only [hrb]; exact Entails.refl _)
      (fun _ _ => Entails.refl _))

private theorem mulScalar_extSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode_radix16 : ctx ⊢ CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl)
    (hproj_from : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projLookupFromSym) ctx (projLookupFromSpec dst src dIn p Q))
    (hproj_sel : ∀ dst tPtr dTab tab Q d,
      AbiCallOk onExit
        (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id)
        ctx (projLookupSelectSpec dst tPtr dTab tab Q d))
    (hadd_proj : ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctx (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    Arm64ExtSound onExit ctx (mulScalarExt pl) mulScalarStackOf .sysv := by
  intro sym cId c sig sp hCall hCc hSig
  rcases hCall with ⟨rfl, rfl, dst, src, dIn, p, Q, rfl⟩ |
    ⟨rfl, rfl, dst, src, dIn, bs, rfl⟩ |
    ⟨rfl, rfl, dst, tPtr, dTab, tab, Q, d, d64, rfl⟩ |
    ⟨rfl, rfl, dst, sPtr, oPtr, dS, dO, p, n, Q, R, rfl⟩ |
    ⟨rfl, rfl, dst, pA, pB, dA, dB, a, b, rfl⟩ |
    ⟨rfl, rfl, dst, src, dIn, p, Q, rfl⟩ <;>
    (simp [mulScalarExt, edwardsMulScalar_ccTable, edwardsMulScalar_ccEntries] at hCc; subst hCc)
  · ms_ext_case hSig, hproj_from dst src dIn p Q
  · ms_ext_case hSig, AbiCallOk.mono_ctx hcode_radix16 (scalar_as_radix_16_atom_ok onExit pl dst src dIn bs)
  · ms_ext_case hSig, hproj_sel dst tPtr dTab tab Q d
  · ms_ext_case hSig, hadd_proj dst sPtr oPtr dS dO p n Q R
  · ms_ext_case hSig, hmul dst pA pB dA dB a b
  · ms_ext_case hSig, hdouble dst src dIn p Q

private theorem mulScalar_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded mulScalarAtom pl)
    (hven : ∀ off ∈ mulScalarCallOffsets, pl.veneerAt mulScalarAtom.id off = none)
    (hExt : Arm64ExtSound onExit ctx (mulScalarExt pl) mulScalarStackOf .sysv) :
    Arm64ProgLinked onExit ctx mulScalarProg (mulScalarExt pl) mulScalarStackOf .sysv := by
  have hVenLoaded : ctx ⊢ AtomVeneersLoaded mulScalarAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_relocs fun r hr hk => hven r.offset (mulScalar_relocs_mem r hr hk))
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rfl) ?_
  intro envCtx hSym _ _ hCallFn
  refine edwardsMulScalar_lowerSoundWith onExit pl ctx envCtx 2480 (fun _ => 2480)
    hcode hVenLoaded (fun _ _ => Nat.le_refl _) ?_ ?_
  · intro desc calleeCc sig spec hMem hCc hSig hEnvCall
    have hRes : pl.resolveTarget desc.target desc.addend = (mulScalarExt pl).symAddr desc.sym ∧
        pl.isUndefWeakTarget desc.target = false ∧ mulScalarStackOf desc.sym = 2480 ∧
        desc.flavor = .sysv := by
      simp only [edwardsMulScalar_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
            mulScalarExt, mulScalarSymAddr, projLookupFromSym, edAddProjNielsSym, fe51MulSym,
            projDoubleSym]; try rfl, rfl, rfl, rfl⟩
    rw [hRes.1]
    rw [hRes.2.2.2, ← hRes.2.2.1] at hSig
    exact ⟨hRes.2.1, hCallFn desc.sym desc.ccId calleeCc sig spec hCc hSig hEnvCall⟩
  · intro desc hMem
    simp only [edwardsMulScalar_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl
    rw [hSym]
    simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl

private theorem length_projNielsTableBytes_of_table8 {ns : List ProjNiels51} {P : EdPoint}
    (h : ProjNielsTable8 ns P) : (projNielsTableBytes ns).length = 1280 := by
  unfold projNielsTableBytes
  rw [EdwardsMulMath.length_flatMap_const _ _ 160 (fun _ _ => EdwardsDefs.length_projNiels51Bytes _), h.1]

private theorem radix16Eval_drop_step (ds : List (BitVec 8)) (idx : Nat) (h : idx < ds.length) :
    radix16Eval (ds.drop idx) = (ds.getD idx 0#8).toInt + 16 * radix16Eval (ds.drop (idx + 1)) := by
  rw [List.drop_eq_getElem_cons h, show ds.getD idx 0#8 = ds[idx] by simp [List.getD, List.getElem?_eq_getElem h]]
  rfl

private theorem edZSmul_init_63 (ds : List (BitVec 8)) (P : EdPoint) (hlen : ds.length = 64)
    (hbnd : -8 ≤ (ds.getD 63 0#8).toInt ∧ (ds.getD 63 0#8).toInt ≤ 8) (hon : edOnCurve P = true) :
    edAdd edZero (edSignedSmul (ds.getD 63 0#8).toInt P) = edZSmul (radix16Eval (ds.drop 63)) P := by
  rw [edSignedSmul_eq_edZSmul (by omega) hon, edAdd_comm,
      edAdd_edZero (EdwardsMulMath.edOnCurve_edZSmul _ hon),
      radix16Eval_drop_step ds 63 (by omega), List.drop_of_length_le (by omega)]
  simp [radix16Eval]

private theorem edZSmul_step_horner (z : Int) (d : BitVec 8) (P : EdPoint)
    (hd : -8 ≤ d.toInt ∧ d.toInt ≤ 8) (hon : edOnCurve P = true) :
    edAdd (edAdd (edZSmul (8 * z) P) (edZSmul (8 * z) P)) (edSignedSmul d.toInt P) =
      edZSmul (d.toInt + 16 * z) P := by
  rw [edZSmul_double (8 * z) hon, edSignedSmul_eq_edZSmul (by omega) hon, ← edZSmul_add _ _ hon]
  congr 1; omega

private theorem ofNat64_sub1 (n : Nat) (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

private theorem trunc8_zext64 (b : BitVec 8) : (BitVec.zeroExtend 64 b).truncate 8 = b := by bv_omega

private abbrev msArch (pl : LinkPlacement) (onExit : ProcessOutcome → Prop) :=
  ProofLib.Core.V5.progArch arm64V4Arch .erased mulScalarProg (mulScalarExt pl) {} (fun o _ => onExit o)

private theorem bupd_reclaim_l {P Q R : SepProp} (h : P ⊢ |==> Q) : (P ∗ R) ⊢ |==> (Q ∗ R) :=
  Entails.trans (sepConj_mono h (Entails.refl R)) (AtomSep.bupd_frame_r Q R)

private theorem bupd_of_entails {P Q : SepProp} (h : P ⊢ Q) : P ⊢ |==> Q :=
  Entails.trans h (AtomSep.bupd_intro Q)

private theorem bupd_pair_sep {P1 Q1 P2 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) : (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  ProofLib.Core.V5.bupd_pair (L := AtomSep.IPM.instIpmLogicAtomSep) h1 h2

private theorem bupd_uninit_pair {a1 a2 : BitVec 64} {bs1 bs2 : List (BitVec 8)} {n1 n2 : Nat}
    (h1 : bs1.length = n1) (h2 : bs2.length = n2) :
    (ptsTo a1 .full bs1 ∗ ptsTo a2 .full bs2) ⊢ |==> (ptsToUninit a1 n1 ∗ ptsToUninit a2 n2) :=
  bupd_pair_sep (bupd_uninit a1 bs1 n1 h1) (bupd_uninit a2 bs2 n2 h2)

private theorem bupd_reclaim_at {a : BitVec 64} {bs : List (BitVec 8)} (n : Nat) {P Q R : SepProp}
    (hlen : bs.length = n) (h1 : P ⊢ ptsTo a .full bs ∗ R) (h2 : (ptsToUninit a n ∗ R) ⊢ Q) :
    P ⊢ |==> Q :=
  Entails.trans h1 (Entails.trans (bupd_reclaim_l (bupd_uninit a bs n hlen)) (AtomSep.bupd_mono h2))

private theorem bupd_idem_entails {P Q : SepProp} (h : P ⊢ |==> Q) : (|==> P) ⊢ |==> Q :=
  Entails.trans (AtomSep.bupd_mono h) (Entails.of_eq (AtomSep.bupd_trans Q))

private theorem ptsTo_encodeLE_w64 (p v : BitVec 64) :
    ptsTo p .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 p .full v := by
  rw [ProofLib.V4.Tactics.val_encodeLE_w64]; rfl

private theorem slot_bnd_bv {a : BitVec 64} {total : Nat} (ha : a.toNat + total ≤ 2 ^ 64)
    (off : BitVec 64) (sz : Nat) (hle : off.toNat + sz ≤ total := by decide)
    (hpos : 0 < sz := by decide) : (a + off).toNat + sz ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega

private theorem ptsToUninit_merge {a : BitVec 64} {m n k : Nat} (hmn : m + n = k)
    (hle : m + n ≤ 2 ^ 64 := by omega) :
    ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n = ptsToUninit a k := by
  subst hmn; exact (AtomSep.ptsToUninit_add hle).symm

private theorem ptsToUninit_split4x40 (p : BitVec 64) :
    ptsToUninit p 160 =
      ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 40 ∗
      ptsToUninit (p + 80#64) 40 ∗ ptsToUninit (p + 120#64) 40 := by
  have h1 : ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 120 = ptsToUninit p 160 := ptsToUninit_merge rfl
  have h2 : ptsToUninit (p + 40#64) 40 ∗ ptsToUninit (p + 80#64) 80 = ptsToUninit (p + 40#64) 120 := by
    simpa [BitVec.add_assoc] using ptsToUninit_merge (a := p + 40#64) (m := 40) (n := 80) (k := 120) rfl
  have h3 : ptsToUninit (p + 80#64) 40 ∗ ptsToUninit (p + 120#64) 40 = ptsToUninit (p + 80#64) 80 := by
    simpa [BitVec.add_assoc] using ptsToUninit_merge (a := p + 80#64) (m := 40) (n := 40) (k := 80) rfl
  rw [← h1, ← h2, ← h3]

private theorem bupd_reclaim_proj_scratch_4x40 (a : BitVec 64) (rproj : Proj51Point) :
    (ptsTo (a + 1344#64) .full (proj51Bytes rproj) ∗ ptsToUninit (a + 1464#64) 8 ∗
     ptsTo (a + 1792#64) .full (proj51Bytes rproj) ∗ ptsToUninit (a + 1912#64) 40) ⊢
      |==> (ptsToUninit (a + 1344#64) 128 ∗ ptsToUninit (a + 1792#64) 40 ∗
            ptsToUninit (a + 1832#64) 40 ∗ ptsToUninit (a + 1872#64) 40 ∗ ptsToUninit (a + 1912#64) 40) := by
  have h1 : ptsTo (a + 1344#64) .full (proj51Bytes rproj) ∗ ptsToUninit (a + 1464#64) 8 ⊢
      |==> ptsToUninit (a + 1344#64) 128 :=
    bupd_reclaim_at 120 (by simp [proj51Bytes]) (Entails.refl _) (Entails.of_eq (by
      simpa [BitVec.add_assoc] using ptsToUninit_merge (a := a + 1344#64) (m := 120) (n := 8) (k := 128) rfl))
  have h2 : ptsTo (a + 1792#64) .full (proj51Bytes rproj) ∗ ptsToUninit (a + 1912#64) 40 ⊢
      |==> ptsToUninit (a + 1792#64) 160 :=
    bupd_reclaim_at 120 (by simp [proj51Bytes]) (Entails.refl _) (Entails.of_eq (by
      simpa [BitVec.add_assoc] using ptsToUninit_merge (a := a + 1792#64) (m := 120) (n := 40) (k := 160) rfl))
  refine Entails.trans (Entails.trans (by sep_perm) (bupd_pair_sep h1 h2)) (AtomSep.bupd_mono ?_)
  have h4 := ptsToUninit_split4x40 (a + 1792#64)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h4
  rw [h4]; exact Entails.refl _

private theorem bupd_reclaim_alloca (a : BitVec 64) (ns : List ProjNiels51) (P : EdPoint)
    (ds : List (BitVec 8)) (comp : Completed51Point) (hns : ProjNielsTable8 ns P) (hds : ds.length = 64) :
    (ptsTo a .full (projNielsTableBytes ns) ∗ ptsTo (a + 1280#64) .full ds ∗
     ptsToUninit (a + 1344#64) 128 ∗ ptsToUninit (a + 1472#64) 160 ∗
     ptsTo (a + 1632#64) .full (completed51Bytes comp) ∗ ptsToUninit (a + 1792#64) 160) ⊢
      |==> ptsToUninit a 1952 := by
  have h012 := bupd_pair_sep
    (bupd_uninit_pair (a1 := a) (a2 := a + 1280#64) (length_projNielsTableBytes_of_table8 hns) hds)
    (bupd_uninit (a + 1632#64) (completed51Bytes comp) 160 (by simp [completed51Bytes]))
  refine Entails.trans (by sep_perm) (Entails.trans (bupd_reclaim_l h012) (AtomSep.bupd_mono ?_))
  have m1 : ptsToUninit a 1280 ∗ ptsToUninit (a + 1280#64) 64 = ptsToUninit a 1344 := ptsToUninit_merge rfl
  have m2 : ptsToUninit a 1344 ∗ ptsToUninit (a + 1344#64) 128 = ptsToUninit a 1472 := ptsToUninit_merge rfl
  have m3 : ptsToUninit a 1472 ∗ ptsToUninit (a + 1472#64) 160 = ptsToUninit a 1632 := ptsToUninit_merge rfl
  have m4 : ptsToUninit a 1632 ∗ ptsToUninit (a + 1632#64) 160 = ptsToUninit a 1792 := ptsToUninit_merge rfl
  have m5 : ptsToUninit a 1792 ∗ ptsToUninit (a + 1792#64) 160 = ptsToUninit a 1952 := ptsToUninit_merge rfl
  rw [← m5, ← m4, ← m3, ← m2, ← m1]; sep_perm

private theorem cond_sub1_add1_ne_true (n : Nat) (hlt : n + 1 < 2 ^ 64) :
    (!(((BitVec.ofNat 64 (n + 1) - 1#64) + 1#64) == 0#64)) = true := by
  have h1 : (BitVec.ofNat 64 (n + 1) - 1#64) + 1#64 = BitVec.ofNat 64 (n + 1) := by bv_omega
  rw [h1]
  have hne : BitVec.ofNat 64 (n + 1) ≠ 0#64 := fun he => by
    have := congrArg BitVec.toNat he; simp at this; omega
  simp [hne]

private theorem split_chunk (bs : List (BitVec 8)) (k m : Nat) (h : bs.length = k + m) :
    ∃ a b : List (BitVec 8), a.length = k ∧ b.length = m ∧ bs = a ++ b :=
  ⟨bs.take k, bs.drop k, by simp [h], by simp [h], (List.take_append_drop k bs).symm⟩

private theorem ptsTo_split_cons {p : BitVec 64} {a b : List (BitVec 8)} {k : Nat}
    (hk : a.length = k) (hb : k + b.length ≤ 2 ^ 64) :
    ptsTo p .full (a ++ b) = ptsTo p .full a ∗ ptsTo (p + BitVec.ofNat 64 k) .full b := by
  rw [AtomSep.ptsTo_append (by omega), hk]

private theorem encode_decode_take (w : ProofLib.V4.MemW) {bs : List (BitVec 8)}
    (h : bs.length = w.bytes) :
    Val.encodeLE w (Val.decodeLE w (List.take w.bytes (List.drop 0 bs))) = bs := by
  rw [List.drop_zero, List.take_of_length_le (by omega)]
  exact ProofLib.V4.Val.encodeLE_decodeLE w h

private theorem ptsTo_split_160 (bs : List (BitVec 8)) (hlen : bs.length = 160) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : List (BitVec 8),
      b0.length = 16 ∧ b1.length = 16 ∧ b2.length = 16 ∧ b3.length = 16 ∧ b4.length = 16 ∧
      b5.length = 16 ∧ b6.length = 16 ∧ b7.length = 16 ∧ b8.length = 16 ∧ b9.length = 16 ∧
      ∀ p : BitVec 64, ptsTo p .full bs =
        ptsTo p .full b0 ∗ ptsTo (p + 16#64) .full b1 ∗ ptsTo (p + 32#64) .full b2 ∗
        ptsTo (p + 48#64) .full b3 ∗ ptsTo (p + 64#64) .full b4 ∗ ptsTo (p + 80#64) .full b5 ∗
        ptsTo (p + 96#64) .full b6 ∗ ptsTo (p + 112#64) .full b7 ∗ ptsTo (p + 128#64) .full b8 ∗
        ptsTo (p + 144#64) .full b9 := by
  obtain ⟨b0, r0, h0, hr0, rfl⟩ := split_chunk bs 16 144 hlen
  obtain ⟨b1, r1, h1, hr1, rfl⟩ := split_chunk r0 16 128 hr0
  obtain ⟨b2, r2, h2, hr2, rfl⟩ := split_chunk r1 16 112 hr1
  obtain ⟨b3, r3, h3, hr3, rfl⟩ := split_chunk r2 16 96 hr2
  obtain ⟨b4, r4, h4, hr4, rfl⟩ := split_chunk r3 16 80 hr3
  obtain ⟨b5, r5, h5, hr5, rfl⟩ := split_chunk r4 16 64 hr4
  obtain ⟨b6, r6, h6, hr6, rfl⟩ := split_chunk r5 16 48 hr5
  obtain ⟨b7, r7, h7, hr7, rfl⟩ := split_chunk r6 16 32 hr6
  obtain ⟨b8, b9, h8, h9, rfl⟩ := split_chunk r7 16 16 hr7
  refine ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun p => ?_⟩
  rw [ptsTo_split_cons h0 (by simp [*]), ptsTo_split_cons h1 (by simp [*]),
    ptsTo_split_cons h2 (by simp [*]), ptsTo_split_cons h3 (by simp [*]),
    ptsTo_split_cons h4 (by simp [*]), ptsTo_split_cons h5 (by simp [*]),
    ptsTo_split_cons h6 (by simp [*]), ptsTo_split_cons h7 (by simp [*]),
    ptsTo_split_cons h8 (by simp [*])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_split_120 (bs : List (BitVec 8)) (hlen : bs.length = 120) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 : List (BitVec 8),
      b0.length = 16 ∧ b1.length = 16 ∧ b2.length = 16 ∧ b3.length = 16 ∧
      b4.length = 16 ∧ b5.length = 16 ∧ b6.length = 16 ∧ b7.length = 8 ∧
      ∀ p : BitVec 64, ptsTo p .full bs =
        ptsTo p .full b0 ∗ ptsTo (p + 16#64) .full b1 ∗ ptsTo (p + 32#64) .full b2 ∗
        ptsTo (p + 48#64) .full b3 ∗ ptsTo (p + 64#64) .full b4 ∗ ptsTo (p + 80#64) .full b5 ∗
        ptsTo (p + 96#64) .full b6 ∗ ptsTo (p + 112#64) .full b7 := by
  obtain ⟨b0, r0, h0, hr0, rfl⟩ := split_chunk bs 16 104 hlen
  obtain ⟨b1, r1, h1, hr1, rfl⟩ := split_chunk r0 16 88 hr0
  obtain ⟨b2, r2, h2, hr2, rfl⟩ := split_chunk r1 16 72 hr1
  obtain ⟨b3, r3, h3, hr3, rfl⟩ := split_chunk r2 16 56 hr2
  obtain ⟨b4, r4, h4, hr4, rfl⟩ := split_chunk r3 16 40 hr3
  obtain ⟨b5, r5, h5, hr5, rfl⟩ := split_chunk r4 16 24 hr4
  obtain ⟨b6, b7, h6, h7, rfl⟩ := split_chunk r5 16 8 hr5
  refine ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, fun p => ?_⟩
  rw [ptsTo_split_cons h0 (by simp [*]), ptsTo_split_cons h1 (by simp [*]),
    ptsTo_split_cons h2 (by simp [*]), ptsTo_split_cons h3 (by simp [*]),
    ptsTo_split_cons h4 (by simp [*]), ptsTo_split_cons h5 (by simp [*]),
    ptsTo_split_cons h6 (by simp [*])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem wpOps_ext_void_bupd {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : Nat → BitVec 64} {sym : SymId} {cc : CallConvId}
    {argVars : List ProofLib.V4.VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {argBvs : List (BitVec 64)} {Pre preRes postRes F : SepProp}
    (hNone : mulScalarProg.fns sym = none)
    (hExt : (mulScalarExt pl).calls sym cc (v4SpecExact cc (argBvs.map (Val.int .w64)) preRes (fun rets => ⌜rets = []⌝ ∗ postRes)))
    (hArgs : envGetList env argVars = argBvs.map (Val.int .w64))
    (hPre : Pre ⊢ |==> (preRes ∗ F))
    (hCont : (postRes ∗ F) ⊢ wpOps (msArch pl onExit) .erased (mulScalarExt pl) {} ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (msArch pl onExit) .erased (mulScalarExt pl) {} ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext_bupd (A := arm64V4Arch) hNone hExt
    (Entails.trans hPre (AtomSep.bupd_mono (sepConj_mono (AtomSep.pure_sepConj_intro_left hArgs (Entails.refl _)) (Entails.refl F)))) ?_
  intro rets; change ((⌜rets = []⌝ ∗ postRes) ∗ F) ⊢ _; rw [AtomSep.sepConj_assoc]
  exact AtomSep.pure_sepConj_elim_left fun hr => by subst hr; exact hCont

private theorem wp_ext_ex {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : Nat → BitVec 64} {sym : SymId} {cc : CallConvId}
    {argVars : List ProofLib.V4.VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {argBvs : List (BitVec 64)}
    {α : Type} {φ : Prop} {ψ : α → Prop} {preMem keepMem F Pre : SepProp} {outMem : α → SepProp}
    (hNone : mulScalarProg.fns sym = none)
    (hExt : (mulScalarExt pl).calls sym cc
      (v4SpecExact cc (argBvs.map (Val.int .w64)) (⌜φ⌝ ∗ preMem) (fun rets => ⌜rets = []⌝ ∗ (∃ₛ x, ⌜ψ x⌝ ∗ outMem x) ∗ keepMem)))
    (hPhi : φ) (hArgs : envGetList env argVars = argBvs.map (Val.int .w64))
    (hPre : Pre ⊢ |==> (preMem ∗ F))
    (hCont : ∀ x, ψ x → (outMem x ∗ keepMem ∗ F) ⊢
      wpOps (msArch pl onExit) .erased (mulScalarExt pl) {} ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (msArch pl onExit) .erased (mulScalarExt pl) {} ab (fun o _ => onExit o)
      (.call sym cc argVars :: rest) env k := by
  refine wpOps_ext_void_bupd hNone hExt hArgs
    (Entails.trans hPre (AtomSep.bupd_mono
      (sepConj_mono (AtomSep.pure_sepConj_intro_left hPhi (Entails.refl _)) (Entails.refl F)))) ?_
  rw [AtomSep.sepConj_assoc]
  refine ProofLib.Core.V5.entails_unpack_exists_left (L := AtomSep.IPM.instIpmLogicAtomSep) fun x => ?_
  change ((⌜ψ x⌝ ∗ outMem x) ∗ (keepMem ∗ F)) ⊢ _; rw [AtomSep.sepConj_assoc]
  exact AtomSep.pure_sepConj_elim_left fun hx => Entails.trans (by sep_perm) (hCont x hx)

private theorem wp_fe51Mul {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : Nat → BitVec 64} {argVars : List ProofLib.V4.VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {Pre F : SepProp}
    {dst pA pB : BitVec 64} {dA dB : Dfrac} {a b : Fe51}
    (ha : Fe51Wide a) (hb : Fe51Wide b)
    (hdst : dst.toNat + 40 ≤ 2 ^ 64) (hpA : pA.toNat + 40 ≤ 2 ^ 64) (hpB : pB.toNat + 40 ≤ 2 ^ 64)
    (hArgs : envGetList env argVars = [.int .w64 pA, .int .w64 pB, .int .w64 dst])
    (hPre : Pre ⊢ |==> ((ptsToUninit dst 40 ∗ ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b)) ∗ F))
    (hCont : ∀ c : Fe51, Fe51Tight c → fe51ToFp c = fpMul (fe51ToFp a) (fe51ToFp b) →
      (ptsTo dst .full (fe51Bytes c) ∗ (ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b)) ∗ F) ⊢
        wpOps (msArch pl onExit) .erased (mulScalarExt pl) {} ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (msArch pl onExit) .erased (mulScalarExt pl) {} ab (fun o _ => onExit o)
      (.call 5 4 argVars :: rest) env k :=
  wp_ext_ex (sym := 5) (cc := 4) (argBvs := [pA, pB, dst]) rfl
    (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, dst, pA, pB, dA, dB, a, b, rfl⟩)
    ⟨rfl, rfl, rfl, ha, hb, hdst, hpA, hpB⟩ hArgs hPre fun c ⟨hct, hcfp⟩ => hCont c hct hcfp

private structure MsEnv where
  pl : LinkPlacement
  onExit : ProcessOutcome → Prop
  ab : Nat → BitVec 64
  outPtr : BitVec 64
  ptPtr : BitVec 64
  scalarPtr : BitVec 64
  dqPt : Dfrac
  dqScalar : Dfrac
  pt : Ed51Point
  P : EdPoint
  Qfinal : EdPoint
  sBytes : List (BitVec 8)
  ds : List (BitVec 8)
  ns : List ProjNiels51

private structure MsHyp (e : MsEnv) : Prop where
  hab : (e.ab 0).toNat + 1952 ≤ 2 ^ 64
  hout : e.outPtr.toNat + 160 ≤ 2 ^ 64
  hon : edOnCurve e.P = true
  hns : ProjNielsTable8 e.ns e.P
  hds_len : e.ds.length = 64
  hds_bnds : ∀ i, i < 64 → -8 ≤ (e.ds.getD i 0#8).toInt ∧ (e.ds.getD i 0#8).toInt ≤ 8

private def msLoopArgs (e : MsEnv) (idx : Nat) : List Val :=
  [.int .w64 e.outPtr, .int .w64 (e.ab 0 + 1280#64), .int .w64 (e.ab 0 + 1632#64),
   .int .w64 (e.ab 0 + 1792#64), .int .w64 (BitVec.ofNat 64 idx), .int .w64 (e.ab 0 + 1952#64)]

private def msPost (e : MsEnv) : List Val → SepProp := fun _ =>
  |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep edwardsMulScalar_l2.allocas e.ab ∗
        (∃ₛ out : Ed51Point, ⌜Ed51Valid out e.Qfinal⌝ ∗ ptsTo e.outPtr .full (ed51Bytes out)) ∗
        ptsTo e.ptPtr e.dqPt (ed51Bytes e.pt) ∗ ptsTo e.scalarPtr e.dqScalar e.sBytes)

private def msCore (e : MsEnv) : SepProp :=
  ptsTo (e.ab 0) .full (projNielsTableBytes e.ns) ∗ ptsTo (e.ab 0 + 1280#64) .full e.ds ∗
  ptsToUninit (e.ab 0 + 1344#64) 128 ∗ ptsToUninit e.outPtr 160 ∗
  ptsTo e.ptPtr e.dqPt (ed51Bytes e.pt) ∗ ptsTo e.scalarPtr e.dqScalar e.sBytes

private def msState (e : MsEnv) (slot1472 slot1632 slot1792 : SepProp) : SepProp :=
  msCore e ∗ slot1472 ∗ slot1632 ∗ slot1792

private abbrev msCtx (e : MsEnv) : MidBlockCtx arm64V4Arch .erased :=
  { prog := mulScalarProg, ext := mulScalarExt e.pl, cfg := {}, onExit := fun o _ => e.onExit o,
    fn := edwardsMulScalar_l2, ab := e.ab, post := msPost e, tailPost := msPost e }

private abbrev msIterState (e : MsEnv) (c : Completed51Point) : SepProp :=
  |==> msState e (ptsToUninit (e.ab 0 + 1472#64) 160)
    (ptsTo (e.ab 0 + 1632#64) .full (completed51Bytes c)) (ptsToUninit (e.ab 0 + 1792#64) 160)

private abbrev MsCont (e : MsEnv) (idx : Nat) (z : Int) : Prop :=
  (idx ≠ 0 → ∀ c : Completed51Point, Completed51Valid c (edZSmul ((e.ds.getD idx 0#8).toInt + 16 * z) e.P) →
    msIterState e c ⊢ (msCtx e).wpBlk 1 (msLoopArgs e (idx - 1))) ∧
  (idx = 0 → ∀ c : Completed51Point, Completed51Valid c (edZSmul ((e.ds.getD idx 0#8).toInt + 16 * z) e.P) →
    msIterState e c ⊢ (msCtx e).wpBlk 4 [.int .w64 e.outPtr, .int .w64 (e.ab 0 + 1632#64)])

local macro "ms_mul" he:ident "," hA:term "," hB:term "," dOff:term "," aOff:term "," bOff:term "," r:ident "," ht:ident "," hv:ident : tactic =>
  `(tactic| (
    refine wp_fe51Mul $hA $hB (slot_bnd_bv ($he).hab $dOff 40)
      (slot_bnd_bv ($he).hab $aOff 40) (slot_bnd_bv ($he).hab $bOff 40) rfl
      (bupd_of_entails (by sep_cancel; exact Entails.refl _)) ?_;
    intro $r $ht $hv))

local macro "ms_mul_reclaim" e:ident "," he:ident "," c:ident "," hA:term "," hB:term "," pr:term "," r:ident "," ht:ident "," hv:ident : tactic =>
  `(tactic| (
    have hcs := ptsTo_completed51_fields (($e).ab 0 + 1632#64) .full $c;
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcs; sep_rw [hcs];
    refine wp_fe51Mul $hA $hB (slot_bnd_bv ($he).hab 1792#64 40)
      (slot_bnd_bv ($he).hab 1632#64 40) (slot_bnd_bv ($he).hab 1752#64 40) rfl
      (Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢
        (ptsTo (($e).ab 0 + 1344#64) .full (proj51Bytes $pr) ∗ ptsToUninit (($e).ab 0 + 1464#64) 8 ∗
         ptsTo (($e).ab 0 + 1792#64) .full (proj51Bytes $pr) ∗ ptsToUninit (($e).ab 0 + 1912#64) 40) ∗ _)
        (Entails.trans (bupd_reclaim_l (bupd_reclaim_proj_scratch_4x40 (($e).ab 0) $pr))
          (AtomSep.bupd_mono (by sep_cancel; exact Entails.refl _)))) ?_;
    intro $r $ht $hv))

local macro "ms_copy_double" e:ident "," he:ident "," c:ident "," hc:ident "," rx:ident "," ry:ident "," rz:ident "," hxt:ident "," hx:ident "," hyt:ident "," hy:ident "," hzt:ident "," hz:ident "," cNext:ident "," hcNext:ident : tactic =>
  `(tactic| (
    have hpr := completed51_as_proj51_valid $hc $hxt $hx $hyt $hy $hzt $hz;
    have hfold_p := (ptsTo_proj51_fields (($e).ab 0 + 1792#64) .full ⟨$rx, $ry, $rz⟩).symm;
    have hfold_c := (ptsTo_completed51_fields (($e).ab 0 + 1632#64) .full $c).symm;
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_p hfold_c;
    sep_rw [hfold_p, hfold_c];
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, hsp⟩ :=
      ptsTo_split_120 (proj51Bytes ⟨$rx, $ry, $rz⟩) (by simp [proj51Bytes]);
    have hsrc := hsp (($e).ab 0 + 1792#64);
    have hdst := (hsp (($e).ab 0 + 1344#64)).symm;
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsrc hdst;
    prog_alloca_split (($e).ab 0 + 1344#64) into [16, 16, 16, 16, 16, 16, 16, 8, 8];
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [hsrc];
    prog_steps_block;
    simp only [encode_decode_take .w128 h0, encode_decode_take .w128 h1, encode_decode_take .w128 h2,
      encode_decode_take .w128 h3, encode_decode_take .w128 h4, encode_decode_take .w128 h5,
      encode_decode_take .w128 h6, encode_decode_take .w64 h7];
    sep_rw [hdst, hsrc.symm];
    refine wp_ext_ex (sym := 6) (cc := 1) (argBvs := [($e).ab 0 + 1344#64, ($e).ab 0 + 1632#64]) rfl
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, ($e).ab 0 + 1632#64, ($e).ab 0 + 1344#64, .full, ⟨$rx, $ry, $rz⟩, _, rfl⟩)
      ⟨rfl, rfl, hpr, slot_bnd_bv ($he).hab 1632#64 160, slot_bnd_bv ($he).hab 1344#64 120⟩ rfl
      (bupd_reclaim_at 160 (by simp [completed51Bytes]) (by sep_cancel; exact Entails.refl _ : _ ⊢ ptsTo (($e).ab 0 + 1632#64) .full (completed51Bytes $c) ∗ _)
        (by sep_cancel; exact Entails.refl _)) ?_;
    intro $cNext $hcNext))

private theorem mulScalar_b4_ok (e : MsEnv) (he : MsHyp e) (comp : Completed51Point)
    (hcomp : Completed51Valid comp e.Qfinal) :
    msIterState e comp ⊢ (msCtx e).wpBlk 4 [.int .w64 e.outPtr, .int .w64 (e.ab 0 + 1632#64)] := by
  dsimp only [MidBlockCtx.wpBlk, msCtx]; prog_enter; prog_steps_block
  have hcomp_exp := ptsTo_completed51_fields (e.ab 0 + 1632#64) .full comp
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcomp_exp
  refine wp_fe51Mul hcomp.1.1 hcomp.1.2.2.2 (by have := he.hout; omega)
    (slot_bnd_bv he.hab 1632#64 40) (slot_bnd_bv he.hab 1752#64 40) rfl
    (bupd_idem_entails (bupd_of_entails (by
      dsimp only [msState, msCore]; rw [hcomp_exp, ptsToUninit_split4x40 e.outPtr]; sep_cancel; exact Entails.refl _))) ?_
  intro xOut hxt hx; prog_steps_block
  refine wp_fe51Mul hcomp.1.2.1 hcomp.1.2.2.1 (slot_bnd_bv he.hout 40#64 40)
    (slot_bnd_bv he.hab 1672#64 40) (slot_bnd_bv he.hab 1712#64 40) rfl
    (bupd_of_entails (by sep_cancel; exact Entails.refl _)) ?_
  intro yOut hyt hy; prog_steps_block
  refine wp_fe51Mul hcomp.1.2.2.1 hcomp.1.2.2.2 (slot_bnd_bv he.hout 80#64 40)
    (slot_bnd_bv he.hab 1712#64 40) (slot_bnd_bv he.hab 1752#64 40) rfl
    (bupd_of_entails (by sep_cancel; exact Entails.refl _)) ?_
  intro zOut hzt hz; prog_steps_block
  refine wp_fe51Mul hcomp.1.1 hcomp.1.2.1 (slot_bnd_bv he.hout 120#64 40)
    (slot_bnd_bv he.hab 1632#64 40) (slot_bnd_bv he.hab 1672#64 40) rfl
    (bupd_of_entails (by sep_cancel; exact Entails.refl _)) ?_
  intro tOut htt ht; prog_steps_block
  have hout_val : Ed51Valid ⟨xOut, yOut, zOut, tOut⟩ e.Qfinal :=
    completed51_as_ed51_valid hcomp hxt hx hyt hy hzt hz htt ht
  dsimp only [msCtx, msPost]
  change _ ⊢ |==> ((⌜(e.ab 0).toNat + 1952 ≤ 2 ^ 64⌝ ∗ ptsToUninit (e.ab 0) 1952 ∗ emp) ∗ _)
  sep_rw [hcomp_exp.symm]
  refine Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢
    (ptsTo (e.ab 0) .full (projNielsTableBytes e.ns) ∗ ptsTo (e.ab 0 + 1280#64) .full e.ds ∗
     ptsToUninit (e.ab 0 + 1344#64) 128 ∗ ptsToUninit (e.ab 0 + 1472#64) 160 ∗
     ptsTo (e.ab 0 + 1632#64) .full (completed51Bytes comp) ∗ ptsToUninit (e.ab 0 + 1792#64) 160) ∗ _) ?_
  refine Entails.trans (bupd_reclaim_l (bupd_reclaim_alloca (e.ab 0) e.ns e.P e.ds comp he.hns he.hds_len))
    (AtomSep.bupd_mono ?_)
  refine Entails.trans ?_ (sepConj_mono (AtomSep.pure_sepConj_intro_left he.hab (Entails.refl _))
    (sepConj_mono (AtomSep.sepExists_intro _ ⟨xOut, yOut, zOut, tOut⟩) (Entails.refl _)))
  refine Entails.trans ?_ (sepConj_mono (Entails.refl _)
    (sepConj_mono (AtomSep.pure_sepConj_intro_left hout_val (Entails.refl _)) (Entails.refl _)))
  rw [ptsTo_ed51_fields e.outPtr .full ⟨xOut, yOut, zOut, tOut⟩]; sep_cancel

private theorem mulScalar_b3_ok (e : MsEnv) (he : MsHyp e) (idx : Nat)
    (edAcc : Ed51Point) (cOld : Completed51Point) (z : Int) (hidx : idx < 63)
    (hed : Ed51Valid edAcc (edAdd (edZSmul (8 * z) e.P) (edZSmul (8 * z) e.P)))
    (hcont : MsCont e idx z) :
    msState e (ptsToUninit (e.ab 0 + 1472#64) 160)
      (ptsTo (e.ab 0 + 1632#64) .full (completed51Bytes cOld))
      (ptsTo (e.ab 0 + 1792#64) .full (ed51Bytes edAcc)) ⊢
      (msCtx e).wpBlk 3 (msLoopArgs e idx) := by
  have hd_bnd := he.hds_bnds idx (by omega)
  have hds_len := he.hds_len
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hsplit⟩ :=
    ptsTo_split_160 (ed51Bytes edAcc) (EdwardsDefs.length_ed51Bytes edAcc)
  have hed_1792 := hsplit (e.ab 0 + 1792#64)
  have hed_1472 := (hsplit (e.ab 0 + 1472#64)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hed_1792 hed_1472
  dsimp only [MidBlockCtx.wpBlk, msCtx, msState, msCore, msLoopArgs]
  prog_enter
  prog_alloca_split (e.ab 0 + 1472#64) into [16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [hed_1792]
  prog_steps_block
  simp only [encode_decode_take .w128 h0, encode_decode_take .w128 h1, encode_decode_take .w128 h2,
    encode_decode_take .w128 h3, encode_decode_take .w128 h4, encode_decode_take .w128 h5,
    encode_decode_take .w128 h6, encode_decode_take .w128 h7, encode_decode_take .w128 h8,
    encode_decode_take .w128 h9]
  sep_rw [hed_1472, hed_1792.symm]
  have hds_idx : e.ds[idx]'(by omega) = e.ds.getD idx 0#8 := by
    simp [List.getD_eq_getElem?_getD, show idx < e.ds.length by omega]
  refine wp_ext_ex (sym := 3) (cc := 3)
    (argBvs := [e.ab 0 + 1792#64, e.ab 0, BitVec.zeroExtend 64 (e.ds[idx]'(by omega))]) rfl
    (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, e.ab 0 + 1792#64, e.ab 0, .full, e.ns, e.P,
      e.ds.getD idx 0#8, BitVec.zeroExtend 64 (e.ds[idx]'(by omega)), rfl⟩)
    ⟨rfl, rfl, by change (BitVec.zeroExtend 64 _).truncate 8 = _; rw [trunc8_zext64, hds_idx], hd_bnd.1, hd_bnd.2, he.hon, he.hns,
      slot_bnd_bv he.hab 1792#64 160, by simpa using slot_bnd_bv he.hab 0#64 1280⟩ rfl
    (bupd_reclaim_at 160 (EdwardsDefs.length_ed51Bytes edAcc)
      (by sep_cancel; exact Entails.refl _ : _ ⊢ ptsTo (e.ab 0 + 1792#64) .full (ed51Bytes edAcc) ∗ _)
      (by sep_cancel; exact Entails.refl _)) ?_
  intro sel hsel; prog_steps_block
  refine wp_ext_ex (sym := 4) (cc := 4)
    (argBvs := [e.ab 0 + 1472#64, e.ab 0 + 1792#64, e.ab 0 + 1632#64]) rfl
    (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, e.ab 0 + 1632#64, e.ab 0 + 1472#64,
      e.ab 0 + 1792#64, .full, .full, edAcc, sel, _, _, rfl⟩)
    ⟨rfl, rfl, rfl, hed, hsel, slot_bnd_bv he.hab 1632#64 160, slot_bnd_bv he.hab 1472#64 160,
      slot_bnd_bv he.hab 1792#64 160⟩ rfl
    (bupd_reclaim_at 160 (by simp [completed51Bytes])
      (by sep_cancel; exact Entails.refl _ : _ ⊢ ptsTo (e.ab 0 + 1632#64) .full (completed51Bytes cOld) ∗ _)
      (by sep_cancel; exact Entails.refl _)) ?_
  intro nextComp hnext_raw
  have hnext : Completed51Valid nextComp (edZSmul ((e.ds.getD idx 0#8).toInt + 16 * z) e.P) := by
    rwa [edZSmul_step_horner z (e.ds.getD idx 0#8) e.P hd_bnd he.hon] at hnext_raw
  prog_steps_block
  have hreclaim :
      (ptsTo (e.ab 0 + 1632#64) .full (completed51Bytes nextComp) ∗
       ptsTo (e.ab 0 + 1472#64) .full (ed51Bytes edAcc) ∗
       ptsTo (e.ab 0 + 1792#64) .full (projNiels51Bytes sel) ∗
       ptsTo (e.ab 0) .full (projNielsTableBytes e.ns) ∗
       ptsTo (e.ab 0 + 1280#64) .full e.ds ∗ ptsToUninit (e.ab 0 + 1344#64) 128 ∗
       ptsToUninit e.outPtr 160 ∗ ptsTo e.ptPtr e.dqPt (ed51Bytes e.pt) ∗
       ptsTo e.scalarPtr e.dqScalar e.sBytes) ⊢
      |==> msState e (ptsToUninit (e.ab 0 + 1472#64) 160)
        (ptsTo (e.ab 0 + 1632#64) .full (completed51Bytes nextComp))
        (ptsToUninit (e.ab 0 + 1792#64) 160) :=
    Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢
      (ptsTo (e.ab 0 + 1472#64) .full (ed51Bytes edAcc) ∗ ptsTo (e.ab 0 + 1792#64) .full (projNiels51Bytes sel)) ∗ _)
      (Entails.trans (bupd_reclaim_l (bupd_uninit_pair (EdwardsDefs.length_ed51Bytes edAcc)
        (EdwardsDefs.length_projNiels51Bytes sel)))
        (AtomSep.bupd_mono (by dsimp only [msState, msCore]; sep_perm)))
  cases idx with
  | zero =>
    prog_branch_false
    exact Entails.trans (by sep_perm) (Entails.trans hreclaim (hcont.2 rfl nextComp hnext))
  | succ idx' =>
    have hcond := cond_sub1_add1_ne_true idx' (by omega)
    prog_branch_true
    rw [ofNat64_sub1 (idx' + 1) (by omega) (by omega)]
    exact Entails.trans (by sep_perm) (Entails.trans hreclaim (hcont.1 (by omega) nextComp hnext))

private theorem mulScalar_b2_ok (e : MsEnv) (he : MsHyp e) (idx : Nat)
    (c2 : Completed51Point) (rx3 ry3 : Fe51) (z : Int) (hidx : idx < 63)
    (hc2 : Completed51Valid c2 (edZSmul (4 * z) e.P))
    (hrx3t : Fe51Tight rx3) (hrx3 : fe51ToFp rx3 = fpMul (fe51ToFp c2.X) (fe51ToFp c2.T))
    (hry3t : Fe51Tight ry3) (hry3 : fe51ToFp ry3 = fpMul (fe51ToFp c2.Y) (fe51ToFp c2.Z))
    (hcont : MsCont e idx z) :
    msState e (ptsToUninit (e.ab 0 + 1472#64) 160)
      (ptsTo (e.ab 0 + 1632#64) .full (fe51Bytes c2.X) ∗ ptsTo (e.ab 0 + 1672#64) .full (fe51Bytes c2.Y) ∗
       ptsTo (e.ab 0 + 1712#64) .full (fe51Bytes c2.Z) ∗ ptsTo (e.ab 0 + 1752#64) .full (fe51Bytes c2.T))
      (ptsTo (e.ab 0 + 1792#64) .full (fe51Bytes rx3) ∗ ptsTo (e.ab 0 + 1832#64) .full (fe51Bytes ry3) ∗
       ptsToUninit (e.ab 0 + 1872#64) 40 ∗ ptsToUninit (e.ab 0 + 1912#64) 40) ⊢
      (msCtx e).wpBlk 2 (msLoopArgs e idx) := by
  dsimp only [MidBlockCtx.wpBlk, msCtx, msState, msCore, msLoopArgs]
  prog_enter; prog_steps_block
  ms_mul he, hc2.1.2.2.1, hc2.1.2.2.2, 1872#64, 1712#64, 1752#64, rz3, hrz3t, hrz3
  ms_copy_double e, he, c2, hc2, rx3, ry3, rz3, hrx3t, hrx3, hry3t, hry3, hrz3t, hrz3, c3, hc3_raw
  have hc3 : Completed51Valid c3 (edZSmul (8 * z) e.P) := by
    rw [edZSmul_double (4 * z) he.hon, show (2 : Int) * (4 * z) = 8 * z by omega] at hc3_raw; exact hc3_raw
  prog_steps_block
  ms_mul_reclaim e, he, c3, hc3.1.1, hc3.1.2.2.2, ⟨rx3, ry3, rz3⟩, rx4, hrx4t, hrx4; prog_steps_block
  ms_mul he, hc3.1.2.1, hc3.1.2.2.1, 1832#64, 1672#64, 1712#64, ry4, hry4t, hry4; prog_steps_block
  ms_mul he, hc3.1.2.2.1, hc3.1.2.2.2, 1872#64, 1712#64, 1752#64, rz4, hrz4t, hrz4
  ms_copy_double e, he, c3, hc3, rx4, ry4, rz4, hrx4t, hrx4, hry4t, hry4, hrz4t, hrz4, c4, hc4; prog_steps_block
  ms_mul_reclaim e, he, c4, hc4.1.1, hc4.1.2.2.2, ⟨rx4, ry4, rz4⟩, ex, hext, hex; prog_steps_block
  ms_mul he, hc4.1.2.1, hc4.1.2.2.1, 1832#64, 1672#64, 1712#64, ey, heyt, hey; prog_steps_block
  ms_mul he, hc4.1.2.2.1, hc4.1.2.2.2, 1872#64, 1712#64, 1752#64, ez, hezt, hez; prog_steps_block
  ms_mul he, hc4.1.1, hc4.1.2.1, 1912#64, 1632#64, 1672#64, et, hett, het; prog_term
  have hed := completed51_as_ed51_valid hc4 hext hex heyt hey hezt hez hett het
  have hfold_ed := (ptsTo_ed51_fields (e.ab 0 + 1792#64) .full ⟨ex, ey, ez, et⟩).symm
  have hfold_c4 := (ptsTo_completed51_fields (e.ab 0 + 1632#64) .full c4).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_ed hfold_c4
  sep_rw [hfold_ed, hfold_c4]
  exact Entails.trans (by dsimp only [msState, msCore]; sep_perm)
    (mulScalar_b3_ok e he idx ⟨ex, ey, ez, et⟩ c4 z hidx hed hcont)

private theorem mulScalar_b1_ok (e : MsEnv) (he : MsHyp e) (idx : Nat)
    (comp : Completed51Point) (z : Int) (hidx : idx < 63)
    (hcomp : Completed51Valid comp (edZSmul z e.P)) (hcont : MsCont e idx z) :
    msIterState e comp ⊢ (msCtx e).wpBlk 1 (msLoopArgs e idx) := by
  dsimp only [MidBlockCtx.wpBlk, msCtx, msLoopArgs]; prog_enter; prog_steps_block
  refine wp_fe51Mul hcomp.1.1 hcomp.1.2.2.2
    (slot_bnd_bv he.hab 1792#64 40) (slot_bnd_bv he.hab 1632#64 40) (slot_bnd_bv he.hab 1752#64 40) rfl
    (bupd_idem_entails (bupd_of_entails (by
      dsimp only [msState, msCore]
      have hcs := ptsTo_completed51_fields (e.ab 0 + 1632#64) .full comp
      have h4 := ptsToUninit_split4x40 (e.ab 0 + 1792#64)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcs h4
      rw [hcs, h4]; sep_cancel; exact Entails.refl _))) ?_
  intro rx1 hrx1t hrx1; prog_steps_block
  ms_mul he, hcomp.1.2.1, hcomp.1.2.2.1, 1832#64, 1672#64, 1712#64, ry1, hry1t, hry1; prog_steps_block
  ms_mul he, hcomp.1.2.2.1, hcomp.1.2.2.2, 1872#64, 1712#64, 1752#64, rz1, hrz1t, hrz1
  ms_copy_double e, he, comp, hcomp, rx1, ry1, rz1, hrx1t, hrx1, hry1t, hry1, hrz1t, hrz1, c1, hc1_raw
  have hc1 : Completed51Valid c1 (edZSmul (2 * z) e.P) := by rwa [edZSmul_double z he.hon] at hc1_raw
  prog_steps_block
  ms_mul_reclaim e, he, c1, hc1.1.1, hc1.1.2.2.2, ⟨rx1, ry1, rz1⟩, rx2, hrx2t, hrx2; prog_steps_block
  ms_mul he, hc1.1.2.1, hc1.1.2.2.1, 1832#64, 1672#64, 1712#64, ry2, hry2t, hry2; prog_steps_block
  ms_mul he, hc1.1.2.2.1, hc1.1.2.2.2, 1872#64, 1712#64, 1752#64, rz2, hrz2t, hrz2
  ms_copy_double e, he, c1, hc1, rx2, ry2, rz2, hrx2t, hrx2, hry2t, hry2, hrz2t, hrz2, c2, hc2_raw
  have hc2 : Completed51Valid c2 (edZSmul (4 * z) e.P) := by
    rw [edZSmul_double (2 * z) he.hon, show (2 : Int) * (2 * z) = 4 * z by omega] at hc2_raw; exact hc2_raw
  prog_steps_block
  ms_mul_reclaim e, he, c2, hc2.1.1, hc2.1.2.2.2, ⟨rx2, ry2, rz2⟩, rx3, hrx3t, hrx3; prog_steps_block
  ms_mul he, hc2.1.2.1, hc2.1.2.2.1, 1832#64, 1672#64, 1712#64, ry3, hry3t, hry3; prog_term
  exact Entails.trans (by dsimp only [msState, msCore]; sep_perm)
    (mulScalar_b2_ok e he idx c2 rx3 ry3 z hidx hc2 hrx3t hrx3 hry3t hry3 hcont)

private theorem mulScalar_b1_loop_ok (e : MsEnv) (he : MsHyp e)
    (hQ : e.Qfinal = edZSmul (radix16Eval e.ds) e.P) :
    ∀ idx : Nat, idx < 63 → ∀ comp : Completed51Point,
      Completed51Valid comp (edZSmul (radix16Eval (e.ds.drop (idx + 1))) e.P) →
      msIterState e comp ⊢ (msCtx e).wpBlk 1 (msLoopArgs e idx) := by
  intro idx
  induction idx with
  | zero =>
    intro _ comp hcomp
    refine mulScalar_b1_ok e he 0 comp (radix16Eval (e.ds.drop 1)) (by omega) hcomp
      ⟨fun hne => absurd rfl hne, fun _ nextComp hnext => ?_⟩
    have hstep := radix16Eval_drop_step e.ds 0 (by have := he.hds_len; omega)
    simp only [List.drop_zero] at hstep; rw [← hstep, ← hQ] at hnext
    exact mulScalar_b4_ok e he nextComp hnext
  | succ idx' ih =>
    intro hidx comp hcomp
    refine mulScalar_b1_ok e he (idx' + 1) comp (radix16Eval (e.ds.drop (idx' + 2))) hidx hcomp
      ⟨fun _ nextComp hnext => ?_, fun heq => absurd heq (Nat.succ_ne_zero _)⟩
    have hstep := radix16Eval_drop_step e.ds (idx' + 1) (by have := he.hds_len; omega)
    rw [← hstep] at hnext; simpa only [Nat.add_sub_cancel] using ih (by omega) nextComp hnext

/-- `AbiCallOk` contract for `<&EdwardsPoint as Mul<&Scalar>>::mul`. -/
theorem edwards_mul_scalar_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr ptPtr scalarPtr : BitVec 64) (dqPt dqScalar : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (sBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom pl)
    (hcode_radix16 : ctx ⊢ CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hven : ∀ off ∈ mulScalarCallOffsets,
      pl.veneerAt rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id off = none := by
      decide)
    (hproj_from : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projLookupFromSym) ctx (projLookupFromSpec dst src dIn p Q))
    (hproj_sel : ∀ dst tPtr dTab tab Q d,
      AbiCallOk onExit
        (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id)
        ctx (projLookupSelectSpec dst tPtr dTab tab Q d))
    (hadd_proj : ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctx (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id)
      ctx (edwardsMulScalarSpec outPtr ptPtr scalarPtr dqPt dqScalar pt P sBytes) := by
  have hExt := mulScalar_extSound hcode_radix16 hproj_from hproj_sel hadd_proj hdouble hmul
  have hLinked := mulScalar_linked hcode hven hExt
  let entrySpec : V4CallSpec SepProp :=
    v4SpecExact 0 ([outPtr, ptPtr, scalarPtr].map (Val.int .w64))
      (⌜Ed51Valid pt P ∧ sBytes.length = 32 ∧ leBytesToNat sBytes < 2 ^ 255 ∧
        outPtr.toNat + 160 ≤ 2 ^ 64 ∧ ptPtr.toNat + 160 ≤ 2 ^ 64 ∧ scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
       ptsToUninit outPtr 160 ∗ ptsTo ptPtr dqPt (ed51Bytes pt) ∗ ptsTo scalarPtr dqScalar sBytes)
      (fun _ =>
       (∃ₛ out : Ed51Point, ⌜Ed51Valid out (edSmul (leBytesToNat sBytes) P)⌝ ∗
         ptsTo outPtr .full (ed51Bytes out)) ∗
       ptsTo ptPtr dqPt (ed51Bytes pt) ∗ ptsTo scalarPtr dqScalar sBytes)
  have hAbi := abiCallOk_of_wpProgCall_ctx hLinked (sym := 7) (ccId := 0) (cc := edwardsMulScalar_cc)
    (tp := 0#64) (spec := entrySpec) (by rfl) (by rfl) (fun args => by
      dsimp only [entrySpec, v4SpecExact]
      rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun hargs => ?_
      subst hargs
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun ⟨hpt_val, hs_len, hs_lt, hout_bnd, hpt_bnd, hscalar_bnd⟩ => ?_
      dsimp only [List.map]
      have hro_pts : ctx ⊢ ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id) .discarded
          (fe51Bytes fe51One) := by
        refine Entails.trans hro_one ?_
        refine Entails.trans (roDataAtomLoaded_ptsTo_bounds
          (atom := lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom) (pl := pl) rfl (by decide)) ?_
        refine AtomSep.pure_sepConj_elim_left fun _ => ?_
        rw [lanon_0Atom_bytes_eq]
        exact Entails.refl _
      refine Entails.trans (sepConj_mono_right _ hro_pts) ?_
      have hon : edOnCurve P = true := hpt_val.2.1
      prog_inline; intro ab _
      prog_enter
      prog_alloca_split (ab 0) into [8, 1272, 64, 128, 16, 16, 8, 16, 16, 8, 16, 16, 8, 16, 16, 8, 160, 160]
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 1952 ≤ 2 ^ 64⌝ ∗ _)
        (AtomSep.pure_sepConj_elim_left fun hab => ?_)
      -- Call 0: projLookupFrom(out := ab 0, self := ptPtr)
      refine wp_ext_ex (sym := 0) (cc := 1) (argBvs := [ptPtr, ab 0]) rfl
        (Or.inl ⟨rfl, rfl, ab 0, ptPtr, dqPt, pt, P, rfl⟩)
        ⟨rfl, rfl, hpt_val, by simpa using slot_bnd_bv hab 0#64 1280, hpt_bnd⟩ rfl
        (bupd_reclaim_at (a := ab 0) (bs := Val.encodeLE .w64 (.int .w64 0#64)) 8 (by decide)
          (Entails.refl _) (by
            have h1280 : ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 1272 = ptsToUninit (ab 0) 1280 :=
              (AtomSep.ptsToUninit_add (by decide)).symm
            exact Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢ (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 1272) ∗ _)
              (Entails.trans (sepConj_mono (Entails.of_eq h1280) (Entails.refl _)) (by sep_cancel; exact Entails.refl _)))) ?_
      intro ns hns; prog_steps_block
      -- Call 1: scalarAsRadix16(out := ab 0 + 1280, in := scalarPtr)
      refine wpOps_ext_void_bupd (sym := 1) (cc := 2) (argBvs := [ab 0 + 1280#64, scalarPtr]) rfl
        (Or.inr <| Or.inl ⟨rfl, rfl, ab 0 + 1280#64, scalarPtr, dqScalar, sBytes, rfl⟩) rfl
        (bupd_of_entails (Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢
            (ptsToUninit (ab 0 + 1280#64) 64 ∗ ptsTo scalarPtr dqScalar sBytes) ∗ _)
          (sepConj_mono (AtomSep.pure_sepConj_intro_left
            ⟨rfl, rfl, hs_len, slot_bnd_bv hab 1280#64 64, hscalar_bnd⟩ (Entails.refl _)) (Entails.refl _)))) ?_
      dsimp only [scalarAsRadix16Spec]
      obtain ⟨hds_len, hds_bnds, hds_eval⟩ :=
        scalarAsRadix16_props hs_len (byte31_lt_128_of_leBytesToNat_lt_two_pow_255 hs_len hs_lt)
      let ds := scalarAsRadix16 sBytes
      have hds63 := ptsTo_bytes_split_at (ab 0 + 1280#64) .full ds 63 (by rw [hds_len]; omega)
        (by rw [hds_len]; exact slot_bnd_bv hab 1280#64 64)
      have hro16 := fe51Bytes_ptsTo16_eq (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id) .discarded fe51One
      refine Entails.trans (by rw [hro16, hds63]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.refl _) ?_
      prog_steps_block
      have h1472_zero := ptsTo_ed51_fe51EdZero_16 (ab 0 + 1472#64) .full
      have hds63_join := hds63.symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd] at h1472_zero hds63_join
      simp only [ProofLib.V4.Tactics.val_encodeLE_w128, ptsTo_encodeLE_w64]
      sep_rw [h1472_zero, hds63_join]
      -- Call 3: projLookupSelect(out := ab 0 + 1792, table := ab 0, d := ds[63])
      have hd63_bnd := hds_bnds 63 (by decide)
      refine wp_ext_ex (sym := 3) (cc := 3)
        (argBvs := [ab 0 + 1792#64, ab 0, BitVec.zeroExtend 64 (ds.getD 63 0#8)]) rfl
        (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, ab 0 + 1792#64, ab 0, .full, ns, P,
          ds.getD 63 0#8, BitVec.zeroExtend 64 (ds.getD 63 0#8), rfl⟩)
        ⟨rfl, rfl, trunc8_zext64 _, hd63_bnd.1, hd63_bnd.2, hon, hns,
          slot_bnd_bv hab 1792#64 160, by simpa using slot_bnd_bv hab 0#64 1280⟩ rfl
        (bupd_of_entails (by sep_cancel; exact Entails.refl _)) ?_
      intro sel63 hsel63; prog_steps_block
      -- Call 4: edAddProjNiels(out := ab 0 + 1632, self := ab 0 + 1472, other := ab 0 + 1792)
      refine wp_ext_ex (sym := 4) (cc := 4)
        (argBvs := [ab 0 + 1472#64, ab 0 + 1792#64, ab 0 + 1632#64]) rfl
        (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, ab 0 + 1632#64, ab 0 + 1472#64,
          ab 0 + 1792#64, .full, .full, fe51EdZero, sel63, _, _, rfl⟩)
        ⟨rfl, rfl, rfl, fe51EdZero_valid, hsel63, slot_bnd_bv hab 1632#64 160, slot_bnd_bv hab 1472#64 160,
          slot_bnd_bv hab 1792#64 160⟩ rfl
        (bupd_of_entails (by sep_cancel; exact Entails.refl _)) ?_
      intro comp63 hcomp63_raw
      have hcomp63 : Completed51Valid comp63 (edZSmul (radix16Eval (ds.drop 63)) P) := by
        rwa [edZSmul_init_63 ds P hds_len hd63_bnd hon] at hcomp63_raw
      prog_pure_n 1
      dsimp only [wpOps, ProofLib.V4.wpTerm, envGetList, ProofLib.V4.envGet]
      let e : MsEnv := ⟨pl, onExit, ab, outPtr, ptPtr, scalarPtr, dqPt, dqScalar,
        pt, P, edSmul (leBytesToNat sBytes) P, sBytes, ds, ns⟩
      have hsmul_eq : e.Qfinal = edZSmul (radix16Eval ds) P := by
        dsimp only [e]; rw [hds_eval]; exact (edZSmul_eq_edSmul (by omega) hon).symm
      refine Entails.trans ?_
        (mulScalar_b1_loop_ok e ⟨hab, hout_bnd, hon, hns, hds_len, hds_bnds⟩ hsmul_eq 62 (by decide) comp63 hcomp63)
      refine Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢
        (ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id) .discarded
           (AsmCore.leBytes128 (fe51One.l1 ++ fe51One.l0)) ∗
         ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id + 16#64) .discarded
           (AsmCore.leBytes128 (fe51One.l3 ++ fe51One.l2)) ∗
         ptsToU64 (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id + 32#64) .discarded
           fe51One.l4) ∗
        (ptsTo (ab 0 + 1472#64) .full (ed51Bytes fe51EdZero) ∗
         ptsTo (ab 0 + 1792#64) .full (projNiels51Bytes sel63)) ∗ _) ?_
      refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      refine Entails.trans (bupd_reclaim_l (bupd_uninit_pair (EdwardsDefs.length_ed51Bytes fe51EdZero)
        (EdwardsDefs.length_projNiels51Bytes sel63))) ?_
      exact AtomSep.bupd_mono (by dsimp only [msState, msCore, e]; sep_perm))
  exact AbiCallOk.conseq
    (spec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec edwardsMulScalar_cc (mulScalarStackOf 7) entrySpec)
    (by dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, edwardsMulScalarSpec, mulScalarStackOf,
          edwardsMulScalar_hints]; decide)
    (fun rb => by
      dsimp only [edwardsMulScalarSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, entrySpec, v4SpecExact,
        ProofLib.Arm64.V4.readCallConvArgs, edwardsMulScalar_cc, List.map,
        ProofLib.Arm64.V4.Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr]
      exact AtomSep.pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, h1, h2, h3, h4, h5, h6⟩ =>
        AtomSep.pure_sepConj_intro_left (by simp [hx8, hx0, hx1])
          (AtomSep.pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ (Entails.refl _)))
    (fun _ _ => Entails.refl _) hAbi

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalar
