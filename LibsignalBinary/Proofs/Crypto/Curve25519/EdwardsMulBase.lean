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
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulPow2 -- proof-setup: allow-public-import
import GeneratedLean.VDec.C25519V5EdMulBaseDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import ProofLib.Arm64.V5

/-!
# Verification of `EdwardsBasepointTable::mul_base` (`EdwardsMulBase`)

Proves `0-sorry` `AbiCallOk` contract `edwards_basepoint_table_mul_base_atom_ok` (`LibsignalBinary`)
for `EdwardsBasepointTable::mul_base` via ProofLib V5 Tier 0 (`MidProg` `wpProgCall`) and the
placement-generic certificate `GeneratedLean.VDec.C25519V5EdMulBaseDecomp`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBase

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp
  ptsTo ptsToU64 ptsToUninit ptsToUninit_add sepConj_assoc sepExists sepExists_intro
  sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left affine_elim
  bupd_intro bupd_mono bupd_sepConj pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 (SymId AllocaId BlockId VarId Op Val MemW V4CallSpec envGet envGetList wpOps wpBlockTerm wpFnTerm)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx arm64V4Arch AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs fnUsesTlsBase
  Arm64AbiLowerSoundTermNoTpidrWith arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
  allocaRes_singleton
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec fnSpecAt_of_abiCallOk_v4)
open ProofLib.Core.V5 (MidProg MidFn wpProgCall_enter midAllocaRes progArch)
open ProofLib.Arm64.V5 (
  mkV4SretSpec Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_ctx wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr0_bupd
  wpProgOps_call_ext_sret wpProgOps_call_ext_sret_bupd midAllocaRes_arm64_eq arm64NoTpidr_to_with
)
open VerifiedLibraries.Common (EdPoint edBasepoint edAdd edSmul edOnCurve leBytesToNat fpMul)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 Fe51Wide Fe51Tight fe51ToFp fe51Bytes fe51One fe51MulSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid Completed51Point completed51Bytes Completed51Valid
  fe51EdZero fe51EdZero_valid AffineNiels51 affineNiels51Bytes AffineNiels51Valid
  length_ed51Bytes length_affineNiels51Bytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSpec edAddAffineNielsSpec affineLookupSelectSpec
  edwardsMulByPow2Spec edwardsBasepointTableMulBaseSpec iterEdDouble
  edSignedSmul affineNielsTableBytes basepointRadix16TableBytes
  AffineNielsTable8 BasepointRadix16Table32
  projDoubleSym edAddAffineNielsSym edwardsMulByPow2Sym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarRecode (
  scalarAsRadix16 scalarAsRadix16_props radix16Eval
  byte31_lt_128_of_leBytesToNat_lt_two_pow_255 scalarAsRadix16Spec scalar_as_radix_16_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  edZSmul edZSmul_eq_edSmul edZSmul_add edZSmul_mul edSignedSmul_eq_edZSmul
  iterEdDouble_edZSmul oddRadix16Sum evenRadix16Sum radix16Eval_odd_even_split
  completed51_as_ed51_valid ptsTo_ed51_fields ptsTo_completed51_fields
  fe51Bytes_ptsTo16_eq ptsTo_ed51_fe51EdZero_16
  ptsTo_flatMap_split_at ptsTo_bytes_split_at roDataAtomLoaded_ptsTo_bounds
  lanon_0Atom_bytes_eq slot_bnd_of_le bupd_uninit length_flatMap_const
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulPow2 (
  mulByPow2CallOffsets edwards_mul_by_pow_2_atom_ok
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edOnCurve_edBasepoint edOnCurve_edSmul
)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom
  rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
)
open GeneratedLean.VDec.C25519V5EdMulBaseDecomp (
  edwardsMulBase_cc edwardsMulBase_ccTable edwardsMulBase_hints
  edwardsMulBase_l1 edwardsMulBase_l2 edwardsMulBase_atom_ok
)

/-- Call-site byte offsets in `EdwardsBasepointTable::mul_base`. -/
@[expose] public def mulBaseCallOffsets : List Nat :=
  [0x38, 0xb4, 0xc4, 0xd4, 0xe4, 0xf4, 0x104, 0x14c, 0x1bc, 0x1cc, 0x1dc, 0x1ec, 0x1fc, 0x20c]

private abbrev mulBaseAtom :=
  rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom
private abbrev bpTableAtom :=
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom
private abbrev affSelAtom :=
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom
private abbrev radix16Atom :=
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
private abbrev oneAtom :=
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom

/-! ## 1. V5 Program, Environment & Live-Veneer Bridge -/

private def mulBaseSym : SymId := 6

private def mulBaseStackOf : SymId → Nat
  | 0 => 0 | 2 => 224 | 3 => 528 | 4 | 5 => 928 | 6 => 1696 | _ => 0

private def mulBaseSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr radix16Atom.id | 1 => pl.atomAddr oneAtom.id
  | 2 => pl.atomAddr affSelAtom.id  | 3 => pl.symAddr edAddAffineNielsSym
  | 4 => pl.symAddr fe51MulSym      | 5 => pl.symAddr edwardsMulByPow2Sym
  | 6 => pl.atomAddr mulBaseAtom.id | _ => 0#64

private def v4Gpr2 (s : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 0 (fun xs => s.pre { x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64 }) (fun _ _ => s.post {} {})

private def v4Gpr3 (s : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 0 (fun xs => s.pre { x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64, x2 := xs.getD 2 0#64 }) (fun _ _ => s.post {} {})

private def v4Sret2 (s : AbiSpec) : V4CallSpec SepProp :=
  mkV4SretSpec 3 2 (fun sret xs => s.pre { x8 := sret, x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64 }) (fun _ _ => s.post {} {})

private def mulBaseExt (pl : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := mulBaseSymAddr pl
    callConvs := edwardsMulBase_ccTable
    calls := fun s cc sp =>
      (s = 0 ∧ cc = 1 ∧ ∃ dst src dq x, sp = v4Gpr2 (scalarAsRadix16Spec dst src dq x)) ∨
      (s = 2 ∧ cc = 2 ∧ ∃ dst tPtr dTab ns P d, sp = v4Gpr3 (affineLookupSelectSpec dst tPtr dTab ns P d)) ∨
      (s = 3 ∧ cc = 3 ∧ ∃ dst sPtr oPtr dS dO p n P Q, sp = v4Sret2 (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q)) ∨
      (s = 4 ∧ cc = 3 ∧ ∃ dst pA pB dA dB a b, sp = v4Sret2 (fe51MulSpec dst pA pB dA dB a b)) ∨
      (s = 5 ∧ cc = 3 ∧ ∃ dst src dIn p Q k, sp = v4Sret2 (edwardsMulByPow2Spec dst src dIn p Q k))
    callsInd := fun _ _ _ => False }

private def mulBaseMidFn : MidFn := { fn := edwardsMulBase_l2, cc := 0, abPred := fun _ => True }
private def mulBaseProg : MidProg := MidProg.add MidProg.empty mulBaseSym mulBaseMidFn
private theorem mulBase_noTls : fnUsesTlsBase edwardsMulBase_l1 = false := by decide +kernel

private theorem mulBase_liveVeneers {pl : LinkPlacement} {ctx : SepProp}
    (hven : ∀ off ∈ mulBaseCallOffsets, pl.veneerAt mulBaseAtom.id off = none) :
    ctx ⊢ AtomLiveVeneersLoaded mulBaseAtom edwardsMulBase_hints pl := by
  have hall :
      mulBaseAtom.relocs.all (fun r =>
        !(r.kind == .call26 || r.kind == .jump26) ||
        !(edwardsMulBase_hints.blocks.any fun b => !b.dead && b.off ≤ r.offset && r.offset < b.off + b.insnsLen * 4) ||
        mulBaseCallOffsets.contains r.offset) = true := by decide +kernel
  refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_)
  have h1 := List.all_eq_true.mp hall r hr
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h1
  apply hven r.offset
  rcases h1 with (hk | hdead) | hmem
  · rcases hkind with hk' | hk' <;> simp [hk'] at hk
  · rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
    have hnb := (List.any_eq_false.mp hdead) b hb; simp [hnd, hlo, hhi] at hnb
  · exact hmem

private theorem mulBase_extSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hradix : ∀ dst src dq x, AbiCallOk onExit (pl.atomAddr radix16Atom.id) ctx (scalarAsRadix16Spec dst src dq x))
    (haff_sel : ∀ dst tPtr dTab ns P d, AbiCallOk onExit (pl.atomAddr affSelAtom.id) ctx (affineLookupSelectSpec dst tPtr dTab ns P d))
    (hadd_aff : ∀ dst sPtr oPtr dS dO p n P Q, AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q))
    (hmul : ∀ dst pA pB dA dB a b, AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2 : ∀ dst src dIn p Q k, AbiCallOk onExit (pl.symAddr edwardsMulByPow2Sym) ctx (edwardsMulByPow2Spec dst src dIn p Q k)) :
    Arm64ExtSound onExit ctx (mulBaseExt pl) mulBaseStackOf .sysv := by
  intro s cId cc sig sp hCall hCc hSig
  rcases hCall with ⟨rfl, rfl, dst, src, dq, x, rfl⟩ | ⟨rfl, rfl, dst, tPtr, dTab, ns, P, d, rfl⟩ |
    ⟨rfl, rfl, dst, sPtr, oPtr, dS, dO, p, n, P, Q, rfl⟩ | ⟨rfl, rfl, dst, pA, pB, dA, dB, a, b, rfl⟩ |
    ⟨rfl, rfl, dst, src, dIn, p, Q, k, rfl⟩
  · cases hCc; exact fnSpecAt_of_abiCallOk_v4 hSig (by dsimp [scalarAsRadix16Spec, mulBaseStackOf]; decide) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hradix dst src dq x)
  · cases hCc; exact fnSpecAt_of_abiCallOk_v4 hSig (by dsimp [affineLookupSelectSpec, mulBaseStackOf]; decide) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (haff_sel dst tPtr dTab ns P d)
  · cases hCc; exact fnSpecAt_of_abiCallOk_v4 hSig (by dsimp [edAddAffineNielsSpec, mulBaseStackOf]; decide) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hadd_aff dst sPtr oPtr dS dO p n P Q)
  · cases hCc; exact fnSpecAt_of_abiCallOk_v4 hSig (by dsimp [fe51MulSpec, mulBaseStackOf]; decide) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hmul dst pA pB dA dB a b)
  · cases hCc; exact fnSpecAt_of_abiCallOk_v4 hSig (by dsimp [edwardsMulByPow2Spec, mulBaseStackOf]; decide) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hpow2 dst src dIn p Q k)

private theorem mulBase_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [hPers : SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded mulBaseAtom pl)
    (hven : ∀ off ∈ mulBaseCallOffsets, pl.veneerAt mulBaseAtom.id off = none)
    (hExt : Arm64ExtSound onExit ctx (mulBaseExt pl) mulBaseStackOf .sysv) :
    Arm64ProgLinked onExit ctx mulBaseProg (mulBaseExt pl) mulBaseStackOf .sysv := by
  refine arm64ProgLinked_add (cc := edwardsMulBase_cc) (arm64ProgLinked_empty hExt) rfl fun envCtx hSymAddr _ _ hCallsEnv => ?_
  have hLowerL1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
      onExit mulBaseAtom pl ctx edwardsMulBase_ccTable edwardsMulBase_cc edwardsMulBase_hints
      edwardsMulBase_l1 envCtx 928 (fun d => mulBaseStackOf d.sym)
      rfl (fun _ h => h) mulBase_noTls hcode (mulBase_liveVeneers hven) edwardsMulBase_atom_ok
      (fun d hd => by
        simp only [edwardsMulBase_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun desc calleeCc sig spec hmem hcc hsig hcall => by
        simp only [edwardsMulBase_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
          refine ⟨rfl, ?_⟩ <;>
          (have h := hCallsEnv _ _ calleeCc sig spec hcc hsig hcall
           simp [mulBaseExt, mulBaseSymAddr, LinkPlacement.resolveTarget,
             edAddAffineNielsSym, fe51MulSym, edwardsMulByPow2Sym] at h ⊢; exact h))
      (hSyms := fun desc hd => by
        simp only [edwardsMulBase_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl; rw [hSymAddr]
        simp [mulBaseExt, mulBaseSymAddr, LinkPlacement.resolveTarget]; rfl)
  exact arm64NoTpidr_to_with
    (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := edwardsMulBase_l2) (fnLo := edwardsMulBase_l1)
      (hPers := hPers) rfl (Entails.refl ctx)
      (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers edwardsMulBase_l1
        ProofLib.V4.L2.L2Hints.default
        (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
        (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
      hLowerL1).forget

/-! ## 2. Pure Arithmetic & Concrete Memory Layout Helpers -/

private theorem bp_slot_bnd {bp : BitVec 64} (hbp : bp.toNat + 30720 ≤ 2 ^ 48)
    {j : Nat} (hj : j < 32) : (bp + BitVec.ofNat 64 (j * 960)).toNat + 960 ≤ 2 ^ 64 := by
  have hj960 : j * 960 < 2 ^ 64 := by omega
  have h1 : (bp + BitVec.ofNat 64 (j * 960)).toNat = bp.toNat + j * 960 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj960, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem pow256_lt_256 (i : Nat) (hi : i < 32) : 256 ^ i < 2 ^ 256 := by
  have hle : 256 ^ i ≤ 256 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : (256 : Nat) ^ 31 < 2 ^ 256 := by decide
  omega

private theorem digit_step_eq (d : BitVec 8) (i : Nat) (acc : Int)
    (hd : -8 ≤ d.toInt ∧ d.toInt ≤ 8) (hi : i < 32) :
    edAdd (edZSmul acc edBasepoint) (edSignedSmul d.toInt (edSmul (256 ^ i) edBasepoint)) =
      edZSmul (acc + d.toInt * (256 ^ i : Int)) edBasepoint := by
  have hp256 := pow256_lt_256 i hi
  rw [edSignedSmul_eq_edZSmul (by omega) (edOnCurve_edSmul hp256 edOnCurve_edBasepoint),
      ← edZSmul_eq_edSmul hp256 edOnCurve_edBasepoint,
      ← edZSmul_mul d.toInt (256 ^ i : Nat) edOnCurve_edBasepoint,
      ← edZSmul_add acc _ edOnCurve_edBasepoint]
  rfl

private theorem length_affineNielsTableBytes_of_table8 {ns : List AffineNiels51} {Q : EdPoint}
    (h : AffineNielsTable8 ns Q) : (affineNielsTableBytes ns).length = 960 := by
  unfold affineNielsTableBytes
  rw [length_flatMap_const _ _ 120 (fun _ _ => EdwardsDefs.length_affineNiels51Bytes _), h.1]

private theorem bp_table_split {bpPtr : BitVec 64} {tabs : List (List AffineNiels51)}
    (hbp_bnd : bpPtr.toNat + 30720 ≤ 2 ^ 48) (htabs : BasepointRadix16Table32 tabs) {j : Nat} (hj : j < 32) :
    ptsTo bpPtr .discarded (basepointRadix16TableBytes tabs) =
      (ptsTo bpPtr .discarded ((tabs.take j).flatMap affineNielsTableBytes) ∗
       ptsTo (bpPtr + BitVec.ofNat 64 (j * 960)) .discarded (affineNielsTableBytes (tabs.getD j [])) ∗
       ptsTo (bpPtr + BitVec.ofNat 64 ((j + 1) * 960)) .discarded
         ((tabs.drop (j + 1)).flatMap affineNielsTableBytes)) := by
  unfold basepointRadix16TableBytes
  exact ptsTo_flatMap_split_at bpPtr .discarded tabs affineNielsTableBytes [] 960 j
    (fun t ht => by
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ht
      have hgetD : tabs.getD k [] = t := by simp [List.getD, List.getElem?_eq_getElem hk, hget]
      rw [← hgetD]; exact length_affineNielsTableBytes_of_table8 (htabs.2 k (by have := htabs.1; omega)))
    (by have := htabs.1; omega) (by have := htabs.1; omega)

private def mbState (ab : AllocaId → BitVec 64) (sret bpPtr scalarPtr : BitVec 64)
    (dqScalar : Dfrac) (sBytes ds : List (BitVec 8)) (tabs : List (List AffineNiels51))
    (acc : Ed51Point) : SepProp :=
  ptsTo (ab 0) .full ds ∗ ptsTo (ab 0 + 64#64) .full (ed51Bytes acc) ∗
  (|==> ptsToUninit (ab 0 + 224#64) 448) ∗ ptsTo bpPtr .discarded (basepointRadix16TableBytes tabs) ∗
  ptsToUninit sret 160 ∗ ptsTo scalarPtr dqScalar sBytes

private def mbPost (ab : AllocaId → BitVec 64) (sret scalarPtr : BitVec 64)
    (dqScalar : Dfrac) (sBytes : List (BitVec 8)) (Q : EdPoint) : List Val → SepProp :=
  fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic edwardsMulBase_l2.allocas ab ∗
      match rets with
      | [] =>
        (sepExists fun out : Ed51Point => ⌜Ed51Valid out Q⌝ ∗ ptsTo sret .full (ed51Bytes out)) ∗
        ptsTo scalarPtr dqScalar sBytes
      | _ => ⌜False⌝)

private abbrev mbWpBlk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (Qpost Qtail : List Val → SepProp)
    (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased mulBaseProg (mulBaseExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (mulBaseExt pl) { tlsBase := 0#64 } edwardsMulBase_l2 ab Qpost Qtail (fun o _ => onExit o) blk args

private abbrev mbWpOps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64) (ops : List Op) (env : List Val) (k : List Val → SepProp) : SepProp :=
  wpOps (progArch arm64V4Arch .erased mulBaseProg (mulBaseExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (mulBaseExt pl) { tlsBase := 0#64 } ab (fun o _ => onExit o) ops env k

private theorem uninit448_split_step (p : BitVec 64) :
    ptsToUninit (p + 224#64) 448 =
      (ptsToUninit (p + 224#64) 8 ∗ ptsToUninit (p + 232#64) 40 ∗ ptsToUninit (p + 272#64) 40 ∗
       ptsToUninit (p + 312#64) 40 ∗ ptsToUninit (p + 352#64) 40 ∗ ptsToUninit (p + 392#64) 160 ∗
       ptsToUninit (p + 552#64) 120) := by
  rw [show (448 : Nat) = 8 + (40 + (40 + (40 + (40 + (160 + 120))))) from rfl]
  iterate 6 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit448_join_step (p : BitVec 64) :
    ptsToUninit (p + 224#64) 8 ∗ ptsToUninit (p + 232#64) 160 ∗
    ptsToUninit (p + 392#64) 160 ∗ ptsToUninit (p + 552#64) 120 = ptsToUninit (p + 224#64) 448 := by
  rw [show (448 : Nat) = 8 + (160 + (160 + 120)) from rfl]
  iterate 3 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit448_eq_b6 (p : BitVec 64) :
    ptsToUninit (p + 224#64) 448 =
      (ptsToUninit (p + 224#64) 168 ∗ ptsToUninit (p + 392#64) 160 ∗ ptsToUninit (p + 552#64) 120) := by
  rw [show (448 : Nat) = 168 + (160 + 120) from rfl]
  iterate 2 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem encodeLE_decodeLE_16 {bs : List (BitVec 8)} (h : bs.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 (List.take MemW.w128.bytes (List.drop 0 bs))) = bs := by
  have ht : List.take MemW.w128.bytes (List.drop 0 bs) = bs := by
    simp [MemW.bytes, List.take_of_length_le (by omega : bs.length ≤ 16)]
  rw [ht, Val.encodeLE_decodeLE .w128 h]

private theorem bv64_mul960 (j : Nat) (hj : j < 32) : BitVec.ofNat 64 j * 960#64 = BitVec.ofNat 64 (j * 960) :=
  (by decide : ∀ k : Fin 32, BitVec.ofNat 64 k.1 * 960#64 = BitVec.ofNat 64 (k.1 * 960)) ⟨j, hj⟩
private theorem bv64_lshr1 (n : Nat) (hn : n < 64) : BitVec.ofNat 64 n >>> (1 : Nat) = BitVec.ofNat 64 (n / 2) :=
  (by decide : ∀ k : Fin 64, BitVec.ofNat 64 k.1 >>> (1 : Nat) = BitVec.ofNat 64 (k.1 / 2)) ⟨n, hn⟩
private theorem bv64_add1 (n : Nat) (hn : n < 64) : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) :=
  (by decide : ∀ k : Fin 64, BitVec.ofNat 64 k.1 + 1#64 = BitVec.ofNat 64 (k.1 + 1)) ⟨n, hn⟩
private theorem bv64_ule64_false (n : Nat) (hn : n < 64) : (64#64).ule (BitVec.ofNat 64 n) = false :=
  (by decide : ∀ k : Fin 64, (64#64).ule (BitVec.ofNat 64 k.1) = false) ⟨n, hn⟩
private theorem bv64_add1_eq64_false (n : Nat) (hn : n < 63) : (BitVec.ofNat 64 n + 1#64 == 64#64) = false :=
  (by decide : ∀ k : Fin 63, (BitVec.ofNat 64 k.1 + 1#64 == 64#64) = false) ⟨n, hn⟩
private theorem bv64_odd_and1_eq0_false (j : Nat) (hj : j < 32) :
    (BitVec.ofNat 64 (2 * j + 1) &&& 1#64 == 0#64) = false :=
  (by decide : ∀ k : Fin 32, (BitVec.ofNat 64 (2 * k.1 + 1) &&& 1#64 == 0#64) = false) ⟨j, hj⟩
private theorem bv64_even_and1_eq0_true (j : Nat) (hj : j < 32) :
    (BitVec.ofNat 64 (2 * j) &&& 1#64 == 0#64) = true :=
  (by decide : ∀ k : Fin 32, (BitVec.ofNat 64 (2 * k.1) &&& 1#64 == 0#64) = true) ⟨j, hj⟩

private theorem bupd_pair_c {A B C D : SepProp} (h1 : A ⊢ |==> C) (h2 : B ⊢ |==> D) :
    (A ∗ B) ⊢ |==> (C ∗ D) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj C D)

private theorem mb_unpack_ex {α : Type} {P : α → Prop} {A : α → SepProp} {R Q : SepProp}
    (h : ∀ x, P x → (A x ∗ R) ⊢ Q) :
    ((sepExists fun x => ⌜P x⌝ ∗ A x) ∗ R) ⊢ Q :=
  ProofLib.Core.V5.entails_unpack_exists_left (L := arm64V4Arch.logic) fun x => by
    change ((⌜P x⌝ ∗ A x) ∗ R) ⊢ Q
    rw [sepConj_assoc]; exact pure_sepConj_elim_left (h x)

private theorem ptsTo_split_16x10 (bs : List (BitVec 8)) (hlen : bs.length = 160) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : List (BitVec 8),
      c0.length = 16 ∧ c1.length = 16 ∧ c2.length = 16 ∧ c3.length = 16 ∧ c4.length = 16 ∧
      c5.length = 16 ∧ c6.length = 16 ∧ c7.length = 16 ∧ c8.length = 16 ∧ c9.length = 16 ∧
      ∀ p : BitVec 64,
        ptsTo p .full bs =
          (ptsTo p .full c0 ∗ ptsTo (p + 16#64) .full c1 ∗ ptsTo (p + 32#64) .full c2 ∗
           ptsTo (p + 48#64) .full c3 ∗ ptsTo (p + 64#64) .full c4 ∗ ptsTo (p + 80#64) .full c5 ∗
           ptsTo (p + 96#64) .full c6 ∗ ptsTo (p + 112#64) .full c7 ∗ ptsTo (p + 128#64) .full c8 ∗
           ptsTo (p + 144#64) .full c9) := by
  refine ⟨bs.take 16, (bs.drop 16).take 16, (bs.drop 32).take 16, (bs.drop 48).take 16,
    (bs.drop 64).take 16, (bs.drop 80).take 16, (bs.drop 96).take 16, (bs.drop 112).take 16,
    (bs.drop 128).take 16, bs.drop 144,
    by simp [hlen], by simp [hlen], by simp [hlen], by simp [hlen], by simp [hlen],
    by simp [hlen], by simp [hlen], by simp [hlen], by simp [hlen], by simp [hlen], fun p => ?_⟩
  have hstep : ∀ (k : Nat), k ≤ 128 →
      ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k) =
        (ptsTo (p + BitVec.ofNat 64 k) .full ((bs.drop k).take 16) ∗
         ptsTo (p + BitVec.ofNat 64 (k + 16)) .full (bs.drop (k + 16))) := fun k hk => by
    have h := ProofLib.Core.V5.ptsTo_split_prefix (L := arm64V4Arch.logic) (addr := p + BitVec.ofNat 64 k)
      (dq := .full) (bs := bs.drop k) (n := 16) (by simp [hlen]; omega) (by simp [hlen]; omega)
    simpa [List.drop_drop, BitVec.add_assoc, BitVec.ofNat_add, Nat.add_comm] using h
  have h0 := hstep 0 (by decide)
  simp only [BitVec.add_zero, List.drop_zero] at h0
  rw [h0, hstep 16 (by decide), hstep 32 (by decide), hstep 48 (by decide),
    hstep 64 (by decide), hstep 80 (by decide), hstep 96 (by decide), hstep 112 (by decide), hstep 128 (by decide)]

private theorem bupd_join_448_step (p : BitVec 64) (ed : Ed51Point) (comp : Completed51Point) (sel : AffineNiels51) :
    (ptsToUninit (p + 224#64) 8 ∗ ptsTo (p + 232#64) .full (ed51Bytes ed) ∗
     ptsTo (p + 392#64) .full (completed51Bytes comp) ∗ ptsTo (p + 552#64) .full (affineNiels51Bytes sel)) ⊢
    |==> ptsToUninit (p + 224#64) 448 := by
  refine Entails.trans (bupd_pair_c (bupd_intro _)
    (bupd_pair_c (bupd_uninit _ _ 160 (length_ed51Bytes ed))
      (bupd_pair_c (bupd_uninit _ _ 160 (by simp [completed51Bytes]))
        (bupd_uninit _ _ 120 (length_affineNiels51Bytes sel))))) (bupd_mono ?_)
  rw [← uninit448_join_step p]; sep_perm

private theorem bupd_join_448_b6 (p : BitVec 64) (ed : Ed51Point) :
    (ptsToUninit (p + 224#64) 168 ∗ ptsTo (p + 392#64) .full (ed51Bytes ed) ∗ ptsToUninit (p + 552#64) 120) ⊢
    |==> ptsToUninit (p + 224#64) 448 := by
  refine Entails.trans (bupd_pair_c (bupd_intro _)
    (bupd_pair_c (bupd_uninit _ _ 160 (length_ed51Bytes ed)) (bupd_intro _))) (bupd_mono ?_)
  rw [uninit448_eq_b6 p]; sep_perm

private theorem bupd_reclaim_672 (ab : AllocaId → BitVec 64) (hab : (ab 0).toNat + 672 ≤ 2 ^ 64)
    (ds : List (BitVec 8)) (hds : ds.length = 64) (acc : Ed51Point) :
    (ptsTo (ab 0) .full ds ∗ ptsTo (ab 0 + 64#64) .full (ed51Bytes acc) ∗ |==> ptsToUninit (ab 0 + 224#64) 448) ⊢
    |==> midAllocaRes arm64V4Arch.logic edwardsMulBase_l2.allocas ab := by
  refine Entails.trans (bupd_pair_c (bupd_uninit _ _ 64 hds)
    (bupd_pair_c (bupd_uninit _ _ 160 (length_ed51Bytes acc)) Entails.rfl)) (bupd_mono ?_)
  rw [show edwardsMulBase_l2.allocas = [{ size := 672, align := 16 }] from rfl,
    midAllocaRes_arm64_eq, allocaRes_singleton]
  have hjoin : ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 64#64) 160 ∗ ptsToUninit (ab 0 + 224#64) 448 =
      ptsToUninit (ab 0) 672 := by
    rw [show (672 : Nat) = 64 + (160 + 448) from rfl]
    iterate 2 (rw [ptsToUninit_add (by decide)])
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [← hjoin]; exact pure_sepConj_intro_left hab (by sep_perm)

section CallHelpers

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
  {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp} {Pre F : SepProp}

private theorem mb_call_select_bupd {tPtr : BitVec 64} {ns : List AffineNiels51} {P : EdPoint} {d : BitVec 8}
    (hArgs : envGetList env argVars = [.int .w64 (ab 0 + 552#64), .int .w64 tPtr, .int .w64 (BitVec.zeroExtend 64 d)])
    (hGuard : -8 ≤ d.toInt ∧ d.toInt ≤ 8 ∧ edOnCurve P = true ∧ AffineNielsTable8 ns P ∧
      (ab 0 + 552#64).toNat + 120 ≤ 2 ^ 64 ∧ tPtr.toNat + 960 ≤ 2 ^ 64)
    (hPre : Pre ⊢ (|==> ptsToUninit (ab 0 + 224#64) 448) ∗ ptsTo tPtr .discarded (affineNielsTableBytes ns) ∗ F)
    (hCont : ∀ sel, AffineNiels51Valid sel (edSignedSmul d.toInt P) →
      (ptsTo (ab 0 + 552#64) .full (affineNiels51Bytes sel) ∗ ptsTo tPtr .discarded (affineNielsTableBytes ns) ∗
       ptsToUninit (ab 0 + 224#64) 8 ∗ ptsToUninit (ab 0 + 232#64) 40 ∗ ptsToUninit (ab 0 + 272#64) 40 ∗
       ptsToUninit (ab 0 + 312#64) 40 ∗ ptsToUninit (ab 0 + 352#64) 40 ∗ ptsToUninit (ab 0 + 392#64) 160 ∗ F) ⊢
      mbWpOps onExit pl ab rest env k) :
    Pre ⊢ mbWpOps onExit pl ab (.call 2 2 argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr0_bupd (nArgs := 3) (xs := [ab 0 + 552#64, tPtr, BitVec.zeroExtend 64 d])
    (F := ptsToUninit (ab 0 + 224#64) 8 ∗ ptsToUninit (ab 0 + 232#64) 40 ∗ ptsToUninit (ab 0 + 272#64) 40 ∗
      ptsToUninit (ab 0 + 312#64) 40 ∗ ptsToUninit (ab 0 + 352#64) 40 ∗ ptsToUninit (ab 0 + 392#64) 160 ∗ F)
    rfl (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 552#64, tPtr, .discarded, ns, P, d, rfl⟩)) hArgs rfl ?_ ?_
  · refine Entails.trans hPre (Entails.trans (bupd_pair_c Entails.rfl (bupd_intro _)) (bupd_mono ?_))
    rw [uninit448_split_step (ab 0)]; dsimp only [affineLookupSelectSpec]
    rcases hGuard with ⟨h1, h2, h3, h4, h5, h6⟩
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, by dsimp [List.getD]; bv_omega, h1, h2, h3, h4, h5, h6⟩ Entails.rfl))
    sep_perm
  · dsimp only [affineLookupSelectSpec]; refine Entails.trans ?_ (mb_unpack_ex hCont); sep_perm

private theorem mb_call_addAff {dst sPtr oPtr : BitVec 64} {p : Ed51Point} {n : AffineNiels51} {P Q : EdPoint}
    (hArgs : envGetList env argVars = [.int .w64 sPtr, .int .w64 oPtr, .int .w64 dst])
    (hGuard : Ed51Valid p P ∧ AffineNiels51Valid n Q ∧
      dst.toNat + 160 ≤ 2 ^ 64 ∧ sPtr.toNat + 160 ≤ 2 ^ 64 ∧ oPtr.toNat + 120 ≤ 2 ^ 64)
    (hPre : Pre ⊢ ptsToUninit dst 160 ∗ ptsTo sPtr .full (ed51Bytes p) ∗ ptsTo oPtr .full (affineNiels51Bytes n) ∗ F)
    (hCont : ∀ comp, Completed51Valid comp (edAdd P Q) →
      (ptsTo dst .full (completed51Bytes comp) ∗ ptsTo sPtr .full (ed51Bytes p) ∗ ptsTo oPtr .full (affineNiels51Bytes n) ∗ F) ⊢
      mbWpOps onExit pl ab rest env k) :
    Pre ⊢ mbWpOps onExit pl ab (.call 3 3 argVars :: rest) env k := by
  refine wpProgOps_call_ext_sret (nArgs := 2) (sretPtr := dst) (xs := [sPtr, oPtr]) (F := F)
    rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dst, sPtr, oPtr, .full, .full, p, n, P, Q, rfl⟩))) hArgs rfl ?_ ?_
  · dsimp only [edAddAffineNielsSpec]; rcases hGuard with ⟨h1, h2, h3, h4, h5⟩
    refine Entails.trans hPre (Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, h1, h2, h3, h4, h5⟩ Entails.rfl)))
    sep_perm
  · dsimp only [edAddAffineNielsSpec]; refine Entails.trans ?_ (mb_unpack_ex hCont); sep_perm

private theorem mb_call_fe51Mul {dst pA pB : BitVec 64} {a b : Fe51}
    (hArgs : envGetList env argVars = [.int .w64 pA, .int .w64 pB, .int .w64 dst])
    (hGuard : Fe51Wide a ∧ Fe51Wide b ∧ dst.toNat + 40 ≤ 2 ^ 64 ∧ pA.toNat + 40 ≤ 2 ^ 64 ∧ pB.toNat + 40 ≤ 2 ^ 64)
    (hPre : Pre ⊢ ptsToUninit dst 40 ∗ ptsTo pA .full (fe51Bytes a) ∗ ptsTo pB .full (fe51Bytes b) ∗ F)
    (hCont : ∀ out, Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b) →
      (ptsTo dst .full (fe51Bytes out) ∗ ptsTo pA .full (fe51Bytes a) ∗ ptsTo pB .full (fe51Bytes b) ∗ F) ⊢
      mbWpOps onExit pl ab rest env k) :
    Pre ⊢ mbWpOps onExit pl ab (.call 4 3 argVars :: rest) env k := by
  refine wpProgOps_call_ext_sret (nArgs := 2) (sretPtr := dst) (xs := [pA, pB]) (F := F)
    rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dst, pA, pB, .full, .full, a, b, rfl⟩)))) hArgs rfl ?_ ?_
  · dsimp only [fe51MulSpec]; rcases hGuard with ⟨h1, h2, h3, h4, h5⟩
    refine Entails.trans hPre (Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, h1, h2, h3, h4, h5⟩ Entails.rfl)))
    sep_perm
  · dsimp only [fe51MulSpec]; refine Entails.trans ?_ (mb_unpack_ex hCont); sep_perm

private theorem mb_call_pow2_bupd {p : Ed51Point} {Q : EdPoint}
    (hArgs : envGetList env argVars = [.int .w64 (ab 0 + 64#64), .int .w64 4#64, .int .w64 (ab 0 + 392#64)])
    (hGuard : Ed51Valid p Q ∧ (ab 0 + 392#64).toNat + 160 ≤ 2 ^ 64 ∧ (ab 0 + 64#64).toNat + 160 ≤ 2 ^ 64)
    (hPre : Pre ⊢ (|==> ptsToUninit (ab 0 + 224#64) 448) ∗ ptsTo (ab 0 + 64#64) .full (ed51Bytes p) ∗ F)
    (hCont : ∀ powPt, Ed51Valid powPt (iterEdDouble 4 Q) →
      (ptsTo (ab 0 + 392#64) .full (ed51Bytes powPt) ∗ ptsTo (ab 0 + 64#64) .full (ed51Bytes p) ∗
       ptsToUninit (ab 0 + 224#64) 168 ∗ ptsToUninit (ab 0 + 552#64) 120 ∗ F) ⊢
      mbWpOps onExit pl ab rest env k) :
    Pre ⊢ mbWpOps onExit pl ab (.call 5 3 argVars :: rest) env k := by
  refine wpProgOps_call_ext_sret_bupd (nArgs := 2) (sretPtr := ab 0 + 392#64) (xs := [ab 0 + 64#64, 4#64])
    (F := ptsToUninit (ab 0 + 224#64) 168 ∗ ptsToUninit (ab 0 + 552#64) 120 ∗ F)
    rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ab 0 + 392#64, ab 0 + 64#64, .full, p, Q, 4, rfl⟩)))) hArgs rfl ?_ ?_
  · refine Entails.trans hPre (Entails.trans (bupd_pair_c Entails.rfl (bupd_intro _)) (bupd_mono ?_))
    rw [uninit448_eq_b6 (ab 0)]; dsimp only [edwardsMulByPow2Spec]
    rcases hGuard with ⟨h1, h2, h3⟩
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, by decide, by decide, h1, h2, h3⟩ Entails.rfl))
    sep_perm
  · dsimp only [edwardsMulByPow2Spec]; refine Entails.trans ?_ (mb_unpack_ex hCont); sep_perm

end CallHelpers

/-! ## 3. V5 Block & Loop Proofs -/

local macro "mb_copy_ed51" srcPt:term "," dstPt:term "," srcAddr:term "," dstAddr:term ","
    hsrc:ident "," hdst:ident : tactic =>
  `(tactic| (
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hsplit_src⟩ :=
      ptsTo_split_16x10 (ed51Bytes ($srcPt)) (length_ed51Bytes ($srcPt))
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9,
      _ha0, _ha1, _ha2, _ha3, _ha4, _ha5, _ha6, _ha7, _ha8, _ha9, hsplit_dst⟩ :=
      ptsTo_split_16x10 (ed51Bytes ($dstPt)) (length_ed51Bytes ($dstPt))
    have $hsrc := hsplit_src ($srcAddr)
    have hdst_old := hsplit_dst ($dstAddr)
    have $hdst := hsplit_src ($dstAddr)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at $hsrc hdst_old $hdst
    rw [$hsrc:term, hdst_old]
    dsimp only [mbWpOps]
    prog_steps_block 20; prog_steps_block 20; prog_steps_block 30
    rw [encodeLE_decodeLE_16 hc0, encodeLE_decodeLE_16 hc1, encodeLE_decodeLE_16 hc2,
      encodeLE_decodeLE_16 hc3, encodeLE_decodeLE_16 hc4, encodeLE_decodeLE_16 hc5,
      encodeLE_decodeLE_16 hc6, encodeLE_decodeLE_16 hc7, encodeLE_decodeLE_16 hc8,
      encodeLE_decodeLE_16 hc9]))

local macro "mb_mul" ab:term "," hab:term "," offD:term "," offA:term "," offB:term ","
    a:term "," b:term "," ha:term "," hb:term "," res:ident "," hres:ident : tactic =>
  `(tactic| (
    dsimp only [mbWpOps]
    prog_steps_block
    refine mb_call_fe51Mul (dst := ($ab) 0 + BitVec.ofNat 64 ($offD))
      (pA := ($ab) 0 + BitVec.ofNat 64 ($offA)) (pB := ($ab) 0 + BitVec.ofNat 64 ($offB))
      (a := $a) (b := $b)
      (by simp [envGetList, envGet, BitVec.add_assoc, BitVec.reduceAdd])
      ⟨$ha, $hb, slot_bnd_of_le $hab (off := $offD) (sz := 40) (by decide),
        slot_bnd_of_le $hab (off := $offA) (sz := 40) (by decide),
        slot_bnd_of_le $hab (off := $offB) (sz := 40) (by decide)⟩
      (by sep_perm) fun $res $hres => ?_))

local macro "mb_digit_step"
    ab:term "," hab:term "," sret:term "," bpPtr:term "," scalarPtr:term ","
    dqScalar:term "," sBytes:term "," ds:term "," tabs:term "," hbp_bnd:term "," htabs:term ","
    hds_len:term "," j:term "," idx:term "," acc:term "," accInt:term "," hj:term ","
    hd_bnd:term "," hacc:term "," nextAcc:ident "," hnextAcc:ident : tactic =>
  `(tactic| (
    have hds_len' : ($ds).length = 64 := $hds_len
    have hds_bnd : (($ab) 0).toNat + ($ds).length ≤ 2 ^ 64 := by
      rw [hds_len']; simpa using slot_bnd_of_le $hab (off := 0) (sz := 64) (by decide)
    have hds_split := ptsTo_bytes_split_at (($ab) 0) .full ($ds) ($idx) (by omega) hds_bnd
    have htab_split := bp_table_split $hbp_bnd $htabs $hj
    rw [hds_split, htab_split]
    prog_steps_block
    refine mb_call_select_bupd (tPtr := ($bpPtr) + BitVec.ofNat 64 (($j) * 960))
      (ns := ($tabs).getD ($j) []) (P := edSmul (256 ^ ($j)) edBasepoint) (d := ($ds).getD ($idx) 0#8)
      (by simp [envGetList, envGet, bv64_mul960 ($j) ($hj), BitVec.add_assoc, BitVec.reduceAdd, MemW.bytes, Val.decodeLE]; try rfl)
      ⟨($hd_bnd).1, ($hd_bnd).2, edOnCurve_edSmul (pow256_lt_256 ($j) ($hj)) edOnCurve_edBasepoint,
        ($htabs).2 ($j) ($hj), slot_bnd_of_le $hab (off := 552) (sz := 120) (by decide), bp_slot_bnd $hbp_bnd $hj⟩
      (by sep_perm) fun sel hsel => ?_
    dsimp only [mbWpOps]
    prog_steps_block
    refine mb_call_addAff (dst := ($ab) 0 + 392#64) (sPtr := ($ab) 0 + 64#64) (oPtr := ($ab) 0 + 552#64)
      (p := $acc) (n := sel) (P := edZSmul ($accInt) edBasepoint)
      (Q := edSignedSmul (($ds).getD ($idx) 0#8).toInt (edSmul (256 ^ ($j)) edBasepoint))
      (by simp [envGetList, envGet, BitVec.add_assoc, BitVec.reduceAdd])
      ⟨$hacc, hsel, slot_bnd_of_le $hab (off := 392) (sz := 160) (by decide),
        slot_bnd_of_le $hab (off := 64) (sz := 160) (by decide), slot_bnd_of_le $hab (off := 552) (sz := 120) (by decide)⟩
      (by sep_perm) fun comp hcomp_raw => ?_
    have hcomp : Completed51Valid comp (edZSmul (($accInt) + (($ds).getD ($idx) 0#8).toInt * (256 ^ ($j) : Int)) edBasepoint) := by
      rwa [digit_step_eq (($ds).getD ($idx) 0#8) ($j) ($accInt) ($hd_bnd) ($hj)] at hcomp_raw
    have hc392 := ptsTo_completed51_fields (($ab) 0 + 392#64) .full comp
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hc392
    rw [hc392]
    mb_mul $ab, $hab, 232, 392, 512, comp.X, comp.T, hcomp.1.1, hcomp.1.2.2.2, nx, hnx
    mb_mul $ab, $hab, 272, 432, 472, comp.Y, comp.Z, hcomp.1.2.1, hcomp.1.2.2.1, ny, hny
    mb_mul $ab, $hab, 312, 472, 512, comp.Z, comp.T, hcomp.1.2.2.1, hcomp.1.2.2.2, nz, hnz
    mb_mul $ab, $hab, 352, 392, 432, comp.X, comp.Y, hcomp.1.1, hcomp.1.2.1, nt, hnt
    let $nextAcc : Ed51Point := ⟨nx, ny, nz, nt⟩
    have $hnextAcc : Ed51Valid ($nextAcc) (edZSmul (($accInt) + (($ds).getD ($idx) 0#8).toInt * (256 ^ ($j) : Int)) edBasepoint) :=
      completed51_as_ed51_valid hcomp hnx.1 hnx.2 hny.1 hny.2 hnz.1 hnz.2 hnt.1 hnt.2
    have hf232 := ptsTo_ed51_fields (($ab) 0 + 232#64) .full ($nextAcc)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf232
    refine Entails.trans (by rw [hf232, hc392, hds_split, htab_split]; sep_perm : _ ⊢
      ptsTo (($ab) 0 + 232#64) .full (ed51Bytes ($nextAcc)) ∗ ptsTo (($ab) 0 + 64#64) .full (ed51Bytes ($acc)) ∗
      ptsTo (($ab) 0 + 392#64) .full (completed51Bytes comp) ∗ ptsTo (($ab) 0 + 552#64) .full (affineNiels51Bytes sel) ∗
      ptsToUninit (($ab) 0 + 224#64) 8 ∗ ptsTo (($ab) 0) .full ($ds) ∗
      ptsTo ($bpPtr) .discarded (basepointRadix16TableBytes ($tabs)) ∗
      ptsToUninit ($sret) 160 ∗ ptsTo ($scalarPtr) ($dqScalar) ($sBytes)) ?_
    mb_copy_ed51 ($nextAcc), ($acc), (($ab) 0 + 232#64), (($ab) 0 + 64#64), h232, h64_nxt
    refine Entails.trans (by rw [h232, h64_nxt]; sep_perm : _ ⊢
      (ptsToUninit (($ab) 0 + 224#64) 8 ∗ ptsTo (($ab) 0 + 232#64) .full (ed51Bytes ($nextAcc)) ∗
       ptsTo (($ab) 0 + 392#64) .full (completed51Bytes comp) ∗ ptsTo (($ab) 0 + 552#64) .full (affineNiels51Bytes sel)) ∗
      (ptsTo (($ab) 0) .full ($ds) ∗ ptsTo (($ab) 0 + 64#64) .full (ed51Bytes ($nextAcc)) ∗
       ptsTo ($bpPtr) .discarded (basepointRadix16TableBytes ($tabs)) ∗
       ptsToUninit ($sret) 160 ∗ ptsTo ($scalarPtr) ($dqScalar) ($sBytes))) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_join_448_step (($ab) 0) ($nextAcc) comp sel)) ?_))

section MulBaseBlocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (ab : AllocaId → BitVec 64) (hab : (ab 0).toNat + 672 ≤ 2 ^ 64)
  (sret bpPtr scalarPtr : BitVec 64) (dqScalar : Dfrac) (sBytes ds : List (BitVec 8))
  (tabs : List (List AffineNiels51)) (hds_len : ds.length = 64) (Qtail : List Val → SepProp)
include hab hds_len

private theorem mulBase_b12_ok (acc : Ed51Point) (Q : EdPoint) (hacc : Ed51Valid acc Q) :
    mbState ab sret bpPtr scalarPtr dqScalar sBytes ds tabs acc ⊢
    mbWpBlk onExit pl ab (mbPost ab sret scalarPtr dqScalar sBytes Q) Qtail 12 [.int .w64 sret] := by
  dsimp only [mbState]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hsplit⟩ :=
    ptsTo_split_16x10 (ed51Bytes acc) (length_ed51Bytes acc)
  have h64 := hsplit (ab 0 + 64#64)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h64
  rw [h64]
  prog_alloca_split sret into [16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
  prog_enter; prog_steps_block 20; prog_steps_block 20; prog_steps_block 20
  rw [encodeLE_decodeLE_16 hc0, encodeLE_decodeLE_16 hc1, encodeLE_decodeLE_16 hc2,
    encodeLE_decodeLE_16 hc3, encodeLE_decodeLE_16 hc4, encodeLE_decodeLE_16 hc5,
    encodeLE_decodeLE_16 hc6, encodeLE_decodeLE_16 hc7, encodeLE_decodeLE_16 hc8,
    encodeLE_decodeLE_16 hc9]
  refine Entails.trans (by rw [h64, hsplit sret]; sep_perm : _ ⊢
    (ptsTo (ab 0) .full ds ∗ ptsTo (ab 0 + 64#64) .full (ed51Bytes acc) ∗ |==> ptsToUninit (ab 0 + 224#64) 448) ∗
    (ptsTo sret .full (ed51Bytes acc) ∗ ptsTo scalarPtr dqScalar sBytes) ∗
    ptsTo bpPtr .discarded (basepointRadix16TableBytes tabs)) ?_
  refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ (affine_elim _)) (by sep_perm))) ?_
  dsimp only [mbPost]
  refine bupd_pair_c (bupd_reclaim_672 ab hab ds hds_len acc)
    (Entails.trans (sepConj_mono_left _ (Entails.trans (pure_sepConj_intro_left hacc Entails.rfl)
      (sepExists_intro (fun out : Ed51Point => ⌜Ed51Valid out Q⌝ ∗ ptsTo sret .full (ed51Bytes out)) acc))) (bupd_intro _))

variable (hbp_bnd : bpPtr.toNat + 30720 ≤ 2 ^ 48) (htabs : BasepointRadix16Table32 tabs)
  (hds_bnds : ∀ k < 64, -8 ≤ (ds.getD k 0#8).toInt ∧ (ds.getD k 0#8).toInt ≤ 8)
include hbp_bnd htabs hds_bnds

private theorem mulBase_even_loop_ok :
    ∀ (rem j : Nat) (acc : Ed51Point), j + rem = 32 → 0 < rem →
      Ed51Valid acc (edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds j) edBasepoint) →
      mbState ab sret bpPtr scalarPtr dqScalar sBytes ds tabs acc ⊢
      mbWpBlk onExit pl ab (mbPost ab sret scalarPtr dqScalar sBytes (edZSmul (radix16Eval ds) edBasepoint))
        Qtail 10 [.int .w64 sret, .int .w64 bpPtr, .int .w64 (ab 0 + 232#64), .int .w64 (ab 0 + 392#64),
          .int .w64 (BitVec.ofNat 64 (2 * j)), .int .w64 (ab 0 + 232#64), .int .w64 960#64,
          .int .w64 (ab 0 + 672#64), .int .w64 (ab 0)] := by
  intro rem; induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ rem' ih =>
    intro j acc hjrem hpos hacc
    have hj : j < 32 := by omega
    dsimp only [mbState]
    prog_enter; prog_steps_block
    prog_branch_false by exact bv64_ule64_false (2 * j) (by omega)
    rw [bv64_lshr1 (2 * j) (by omega), show 2 * j / 2 = j by omega]
    prog_enter
    mb_digit_step ab, hab, sret, bpPtr, scalarPtr, dqScalar, sBytes, ds, tabs, hbp_bnd, htabs, hds_len,
      j, (2 * j), acc, (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds j), hj,
      (hds_bnds (2 * j) (by omega)), hacc, nextAcc, hnextAcc
    have hnextAcc' : Ed51Valid nextAcc (edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds (j + 1)) edBasepoint) := by
      rwa [show 16 * oddRadix16Sum ds 32 + evenRadix16Sum ds j + (ds.getD (2 * j) 0#8).toInt * (256 ^ j : Int) =
        16 * oddRadix16Sum ds 32 + evenRadix16Sum ds (j + 1) by simp only [evenRadix16Sum]; omega] at hnextAcc
    prog_branch_true by simp [bne, bv64_add1_eq64_false (2 * j) (by omega)]
    rw [bv64_add1 (2 * j) (by omega)]
    prog_enter; prog_steps_block
    prog_branch_true by simp [bne, bv64_odd_and1_eq0_false j hj]
    prog_enter; prog_steps_block
    cases rem' with
    | zero =>
      have hj31 : j = 31 := by omega
      subst hj31
      prog_branch_true by decide
      have hfin : Ed51Valid nextAcc (edZSmul (radix16Eval ds) edBasepoint) := by
        rwa [radix16Eval_odd_even_split ds hds_len] at hnextAcc'
      exact Entails.trans (by dsimp only [mbState]; sep_perm)
        (mulBase_b12_ok ab hab sret bpPtr scalarPtr dqScalar sBytes ds tabs hds_len Qtail nextAcc _ hfin)
    | succ rem'' =>
      prog_branch_false by exact bv64_add1_eq64_false (2 * j + 1) (by omega)
      rw [bv64_add1 (2 * j + 1) (by omega), show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
      prog_enter; prog_steps_block
      prog_branch_false by simp [bne, bv64_even_and1_eq0_true (j + 1) (by omega)]
      exact Entails.trans (by dsimp only [mbState]; sep_perm) (ih (j + 1) nextAcc (by omega) (by omega) hnextAcc')

private theorem mulBase_b6_ok (acc : Ed51Point)
    (hacc : Ed51Valid acc (edZSmul (oddRadix16Sum ds 32) edBasepoint)) :
    mbState ab sret bpPtr scalarPtr dqScalar sBytes ds tabs acc ⊢
    mbWpBlk onExit pl ab (mbPost ab sret scalarPtr dqScalar sBytes (edZSmul (radix16Eval ds) edBasepoint))
      Qtail 6 [.int .w64 sret, .int .w64 bpPtr, .int .w64 (ab 0 + 232#64), .int .w64 (ab 0 + 672#64)] := by
  dsimp only [mbState]
  prog_enter; prog_steps_block
  refine mb_call_pow2_bupd rfl
    ⟨hacc, slot_bnd_of_le hab (off := 392) (sz := 160) (by decide),
      slot_bnd_of_le hab (off := 64) (sz := 160) (by decide)⟩
    (by sep_perm) fun powPt hpow_raw => ?_
  have hpow : Ed51Valid powPt (edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds 0) edBasepoint) := by
    rwa [show iterEdDouble 4 (edZSmul (oddRadix16Sum ds 32) edBasepoint) =
      edZSmul (16 * oddRadix16Sum ds 32 + evenRadix16Sum ds 0) edBasepoint by
      rw [iterEdDouble_edZSmul 4 _ edOnCurve_edBasepoint]; simp [evenRadix16Sum]] at hpow_raw
  mb_copy_ed51 powPt, acc, (ab 0 + 392#64), (ab 0 + 64#64), h392, h64_pow
  prog_enter; prog_steps_block
  refine Entails.trans (by rw [h392, h64_pow]; sep_perm : _ ⊢
    (ptsToUninit (ab 0 + 224#64) 168 ∗ ptsTo (ab 0 + 392#64) .full (ed51Bytes powPt) ∗ ptsToUninit (ab 0 + 552#64) 120) ∗
    (ptsTo (ab 0) .full ds ∗ ptsTo (ab 0 + 64#64) .full (ed51Bytes powPt) ∗
     ptsTo bpPtr .discarded (basepointRadix16TableBytes tabs) ∗ ptsToUninit sret 160 ∗
     ptsTo scalarPtr dqScalar sBytes)) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_join_448_b6 (ab 0) powPt))
    (Entails.trans (by dsimp only [mbState]; sep_perm)
      (mulBase_even_loop_ok ab hab sret bpPtr scalarPtr dqScalar sBytes ds tabs hds_len Qtail
        hbp_bnd htabs hds_bnds 32 0 powPt rfl (by decide) hpow))

private theorem mulBase_odd_loop_ok :
    ∀ (rem j : Nat) (acc : Ed51Point), j + rem = 32 → 0 < rem →
      Ed51Valid acc (edZSmul (oddRadix16Sum ds j) edBasepoint) →
      mbState ab sret bpPtr scalarPtr dqScalar sBytes ds tabs acc ⊢
      mbWpBlk onExit pl ab (mbPost ab sret scalarPtr dqScalar sBytes (edZSmul (radix16Eval ds) edBasepoint))
        Qtail 2 [.int .w64 sret, .int .w64 bpPtr, .int .w64 (ab 0 + 232#64), .int .w64 (ab 0),
          .int .w64 (BitVec.ofNat 64 (2 * j)), .int .w64 (ab 0 + 392#64), .int .w64 960#64, .int .w64 (ab 0 + 672#64)] := by
  intro rem; induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ rem' ih =>
    intro j acc hjrem hpos hacc
    have hj : j < 32 := by omega
    dsimp only [mbState]
    prog_enter; prog_steps_block
    prog_branch_false by exact bv64_add1_eq64_false (2 * j) (by omega)
    rw [bv64_add1 (2 * j) (by omega)]
    prog_enter; prog_steps_block
    prog_branch_false by exact bv64_odd_and1_eq0_false j hj
    prog_enter; prog_steps_block
    prog_branch_false by exact bv64_ule64_false (2 * j + 1) (by omega)
    rw [bv64_lshr1 (2 * j + 1) (by omega), show (2 * j + 1) / 2 = j by omega]
    prog_enter
    mb_digit_step ab, hab, sret, bpPtr, scalarPtr, dqScalar, sBytes, ds, tabs, hbp_bnd, htabs, hds_len,
      j, (2 * j + 1), acc, (oddRadix16Sum ds j), hj,
      (hds_bnds (2 * j + 1) (by omega)), hacc, nextAcc, hnextAcc
    have hnextAcc' : Ed51Valid nextAcc (edZSmul (oddRadix16Sum ds (j + 1)) edBasepoint) := by
      simpa [oddRadix16Sum] using hnextAcc
    cases rem' with
    | zero =>
      have hj31 : j = 31 := by omega
      subst hj31
      prog_branch_false by decide
      exact Entails.trans (by dsimp only [mbState]; sep_perm)
        (mulBase_b6_ok ab hab sret bpPtr scalarPtr dqScalar sBytes ds tabs hds_len Qtail
          hbp_bnd htabs hds_bnds nextAcc hnextAcc')
    | succ rem'' =>
      prog_branch_true by simp [bne, bv64_add1_eq64_false (2 * j + 1) (by omega)]
      rw [bv64_add1 (2 * j + 1) (by omega), show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
      prog_enter; prog_steps_block
      prog_branch_true by exact bv64_even_and1_eq0_true (j + 1) (by omega)
      exact Entails.trans (by dsimp only [mbState]; sep_perm) (ih (j + 1) nextAcc (by omega) (by omega) hnextAcc')

end MulBaseBlocks

/-! ## 4. Main Exported Contract -/

/-- `AbiCallOk` contract for `EdwardsBasepointTable::mul_base`. -/
public theorem edwards_basepoint_table_mul_base_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr scalarPtr : BitVec 64) (dqScalar : Dfrac) (sBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom pl)
    (hcode_radix16 : ctx ⊢ CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl)
    (hcode_pow2 : ctx ⊢ CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom pl)
    (hro_bp : ctx ⊢ RODataAtomLoaded rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hBpTab : ∃ tabs,
      basepointRadix16TableBytes tabs =
        rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.bytes ∧
      BasepointRadix16Table32 tabs)
    (hven : ∀ off ∈ mulBaseCallOffsets,
      pl.veneerAt rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id off = none := by
      decide)
    (hven_pow2 : ∀ off ∈ mulByPow2CallOffsets,
      pl.veneerAt rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id off = none := by
      decide)
    (hsym_pow2 :
      pl.symAddr edwardsMulByPow2Sym =
        pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id := by
      decide)
    (haff_sel : ∀ dst tPtr dTab ns P d,
      AbiCallOk onExit
        (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id)
        ctx (affineLookupSelectSpec dst tPtr dTab ns P d))
    (hadd_aff : ∀ dst sPtr oPtr dS dO p n P Q,
      AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q))
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id)
      ctx
      (edwardsBasepointTableMulBaseSpec
        (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
        outPtr scalarPtr dqScalar sBytes) := by
  have hpow2_ok : ∀ dst src dIn p Q k,
      AbiCallOk onExit (pl.symAddr edwardsMulByPow2Sym) ctx (edwardsMulByPow2Spec dst src dIn p Q k) :=
    fun dst src dIn p Q k => by rw [hsym_pow2]; exact edwards_mul_by_pow_2_atom_ok dst src dIn p Q k hcode_pow2 hven_pow2 hdouble hmul
  have hradix_ok : ∀ dst src dq x,
      AbiCallOk onExit (pl.atomAddr radix16Atom.id) ctx (scalarAsRadix16Spec dst src dq x) :=
    fun dst src dq x => AbiCallOk.mono_ctx hcode_radix16 (scalar_as_radix_16_atom_ok onExit pl dst src dq x)
  have hLinked := mulBase_linked hcode hven (mulBase_extSound hradix_ok haff_sel hadd_aff hmul hpow2_ok)
  let spec0 := edwardsBasepointTableMulBaseSpec (pl.atomAddr bpTableAtom.id) outPtr scalarPtr dqScalar sBytes
  let topSpec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args => match args with
        | [.int .w64 sret, .int .w64 a0, .int .w64 a1] => spec0.pre { x8 := sret, x0 := a0, x1 := a1 }
        | _ => ⌜False⌝
      post := fun _ rets => match rets with
        | [] => spec0.post {} {}
        | _ => ⌜False⌝ }
  have hAbi := abiCallOk_of_wpProgCall_ctx (sym := mulBaseSym) (ccId := 0) (cc := edwardsMulBase_cc)
    (tp := 0#64) (spec := topSpec) hLinked rfl rfl ?_
  · exact AbiCallOk.conseq
      (by dsimp [spec0, edwardsBasepointTableMulBaseSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, mulBaseStackOf]; decide)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hAbi
  · intro args
    obtain ⟨tabs, htabs_bytes, htabs⟩ := hBpTab
    have hbp_len : bpTableAtom.bytes.length = bpTableAtom.size := by
      rw [← htabs_bytes]; unfold basepointRadix16TableBytes
      rw [length_flatMap_const _ _ 960 (fun t ht => by
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ht
        have hgetD : tabs.getD k [] = t := by simp [List.getD, List.getElem?_eq_getElem hk, hget]
        rw [← hgetD]; exact length_affineNielsTableBytes_of_table8 (htabs.2 k (by have := htabs.1; omega))), htabs.1]
      rfl
    refine wpProgCall_enter (A := arm64V4Arch) (P := mulBaseProg) (sym := mulBaseSym) (mf := mulBaseMidFn) rfl rfl fun ab _ => ?_
    dsimp only [topSpec, mulBaseMidFn]
    split
    · rename_i sret bpPtr scPtr
      dsimp only [spec0, edwardsBasepointTableMulBaseSpec, List.map]
      have hro_bp' := Entails.trans hro_bp (roDataAtomLoaded_ptsTo_bounds (atom := bpTableAtom) (pl := pl) rfl hbp_len)
      rw [← htabs_bytes] at hro_bp'
      have hro_one' := Entails.trans hro_one (roDataAtomLoaded_ptsTo_bounds (atom := oneAtom) (pl := pl) rfl (by decide))
      rw [lanon_0Atom_bytes_eq, fe51Bytes_ptsTo16_eq] at hro_one'
      have hall_eq : midAllocaRes arm64V4Arch.logic edwardsMulBase_l2.allocas ab =
          (⌜(ab 0).toNat + 672 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 672 ∗ emp) := by
        rw [show edwardsMulBase_l2.allocas = [{ size := 672, align := 16 }] from rfl, midAllocaRes_arm64_eq, allocaRes_singleton]
      refine Entails.trans (sepConj_mono (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hro_bp' hro_one'))) (Entails.of_eq hall_eq)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜(pl.atomAddr bpTableAtom.id).toNat % bpTableAtom.align.max 1 = 0 ∧ (pl.atomAddr bpTableAtom.id).toNat + bpTableAtom.size ≤ 2 ^ 48⌝ ∗
        ⌜(pl.atomAddr oneAtom.id).toNat % oneAtom.align.max 1 = 0 ∧ (pl.atomAddr oneAtom.id).toNat + oneAtom.size ≤ 2 ^ 48⌝ ∗
        ⌜sret = outPtr ∧ bpPtr = pl.atomAddr bpTableAtom.id ∧ scPtr = scalarPtr ∧
          sBytes.length = 32 ∧ leBytesToNat sBytes < 2 ^ 255 ∧ outPtr.toNat + 160 ≤ 2 ^ 64 ∧ scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        ⌜(ab 0).toNat + 672 ≤ 2 ^ 64⌝ ∗
        ptsToUninit outPtr 160 ∗ ptsTo scalarPtr dqScalar sBytes ∗ ptsToUninit (ab 0) 672 ∗
        ptsTo (pl.atomAddr bpTableAtom.id) .discarded (basepointRadix16TableBytes tabs) ∗
        ptsTo (pl.atomAddr oneAtom.id) .discarded (Arm64.leBytes128 (fe51One.l1 ++ fe51One.l0)) ∗
        ptsTo (pl.atomAddr oneAtom.id + 16#64) .discarded (Arm64.leBytes128 (fe51One.l3 ++ fe51One.l2)) ∗
        ptsToU64 (pl.atomAddr oneAtom.id + 32#64) .discarded fe51One.l4 ∗ emp) ?_
      refine pure_sepConj_elim_left fun hbp_p => pure_sepConj_elim_left fun _ =>
        pure_sepConj_elim_left fun ⟨rfl, hbp_eq, rfl, hs_len, hs_lt, _, hscalar_bnd⟩ =>
        pure_sepConj_elim_left fun hab672 => ?_
      change _ ⊢ wpFnTerm _ _ _ _ _ _
        (mbPost ab sret scPtr dqScalar sBytes (edSmul (leBytesToNat sBytes) edBasepoint))
        (mbPost ab sret scPtr dqScalar sBytes (edSmul (leBytesToNat sBytes) edBasepoint)) _ _
      prog_alloca_split (ab 0) into [64, 608]
      prog_enter; prog_steps_block
      let F0 : SepProp :=
        ptsToUninit sret 160 ∗ ptsToUninit (ab 0 + 64#64) 608 ∗
        ptsTo bpPtr .discarded (basepointRadix16TableBytes tabs) ∗
        ptsTo (pl.atomAddr oneAtom.id) .discarded (Arm64.leBytes128 (fe51One.l1 ++ fe51One.l0)) ∗
        ptsTo (pl.atomAddr oneAtom.id + 16#64) .discarded (Arm64.leBytes128 (fe51One.l3 ++ fe51One.l2))
      refine wpProgOps_call_ext_gpr0 (nArgs := 2) (xs := [ab 0, scPtr]) (F := F0)
        rfl (Or.inl ⟨rfl, rfl, ab 0, scPtr, dqScalar, sBytes, rfl⟩) rfl rfl ?_ ?_
      · dsimp only [scalarAsRadix16Spec]
        refine Entails.trans (by dsimp only [F0]; rw [hbp_eq]; sep_perm : _ ⊢
          (ptsToUninit (ab 0) 64 ∗ ptsTo scPtr dqScalar sBytes) ∗
          (F0 ∗ (ptsToU64 (pl.atomAddr oneAtom.id + 32#64) .discarded fe51One.l4 ∗ emp)))
          (sepConj_mono
            (pure_sepConj_intro_left ⟨rfl, rfl, hs_len, by simpa using slot_bnd_of_le hab672 (off := 0) (sz := 64) (by decide), hscalar_bnd⟩ Entails.rfl)
            (Entails.trans (sepConj_mono_right F0 (affine_elim _)) (by sep_perm)))
      dsimp only [scalarAsRadix16Spec, F0]
      prog_alloca_split (ab 0 + 64#64) into [16, 16, 8, 16, 16, 8, 16, 16, 8, 16, 16, 8, 448]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_steps_block
      prog_enter; prog_steps_block
      simp only [ProofLib.V4.Tactics.val_encodeLE_w128, ProofLib.V4.Tactics.val_encodeLE_w64]
      have hzero := ptsTo_ed51_fe51EdZero_16 (ab 0 + 64#64) .full
      simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64] at hzero
      obtain ⟨hds_len, hds_bnds, hds_eval⟩ :=
        scalarAsRadix16_props hs_len (byte31_lt_128_of_leBytesToNat_lt_two_pow_255 hs_len hs_lt)
      let ds := scalarAsRadix16 sBytes
      rw [← show edZSmul (radix16Eval ds) edBasepoint = edSmul (leBytesToNat sBytes) edBasepoint by
        rw [hds_eval, edZSmul_eq_edSmul (by omega) edOnCurve_edBasepoint]]
      refine Entails.trans (by rw [← hzero]; sep_perm : _ ⊢
        (ptsToUninit (ab 0 + 224#64) 448 ∗ ptsTo (ab 0) .full ds ∗ ptsTo (ab 0 + 64#64) .full (ed51Bytes fe51EdZero) ∗
         ptsTo bpPtr .discarded (basepointRadix16TableBytes tabs) ∗ ptsToUninit sret 160 ∗ ptsTo scPtr dqScalar sBytes) ∗
        (ptsTo (pl.atomAddr oneAtom.id) .discarded (Arm64.leBytes128 (fe51One.l1 ++ fe51One.l0)) ∗
         ptsTo (pl.atomAddr oneAtom.id + 16#64) .discarded (Arm64.leBytes128 (fe51One.l3 ++ fe51One.l2)))) ?_
      refine Entails.trans (sepConj_mono_right _ (affine_elim _))
        (Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 224#64) 448 ∗ _)
          (Entails.trans (sepConj_mono_left _ (bupd_intro _))
            (Entails.trans (by dsimp only [mbState]; sep_perm)
              (mulBase_odd_loop_ok ab hab672 sret bpPtr scPtr dqScalar sBytes ds tabs hds_len _
                (by rw [hbp_eq]; exact show _ + 30720 ≤ 2 ^ 48 from hbp_p.2)
                htabs hds_bnds 32 0 fe51EdZero rfl (by decide)
                (by simpa [oddRadix16Sum, edZSmul] using fe51EdZero_valid)))))
    · exact Entails.trans (by sep_perm : (ctx ∗ ⌜False⌝) ∗ _ ⊢ ⌜False⌝ ∗ (ctx ∗ _)) (pure_sepConj_elim_left False.elim)

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBase
