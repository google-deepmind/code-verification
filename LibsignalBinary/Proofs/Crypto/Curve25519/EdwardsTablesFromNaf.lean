/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust.Proofs.Contracts -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import ProofLib.Arm64.V5
import GeneratedLean.VDec.C25519V5EdNafLookupFromDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase

/-!
# Verification of `NafLookupTable5<ProjectiveNielsPoint>::from` (`EdwardsTablesFromNaf`)

Proves `naf_lookup5_from_atom_ok_ctx` and `naf_lookup5_from_atom_ok` (`0-sorry`) for
constructing the 8-entry width-5 NAF `ProjectiveNielsPoint` lookup table `[1·P, 3·P, ..., 15·P]`
in `LibsignalBinary` via ProofLib V5 (`GeneratedLean.VDec.C25519V5EdNafLookupFromDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromNaf

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk AbiSpec Entails emp
  ptsTo ptsToUninit ptsToU64 ptsToU128 sepConj_mono_left sepConj_mono_right sepExists
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Common (EdPoint edAdd edSmul edOnCurve)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open ProofLib.V4 (AllocaId SymId Val V4CallSpec wpBlockTerm)
open ProofLib.Arm64.V4 (arm64V4Arch Arm64EnvCtx readCallConvArgs readCallConvRets)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (
  arm64ProgLinked_single abiCallOk_seam_fnSpecAt abiCallOk_of_wpProgCall_ctx
  arm64WpProgOps_call_ext
)
open LibsignalBinary.Generated.Crypto (
  rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom
)
open GeneratedLean.VDec.C25519V5EdNafLookupFromDecomp (
  c25519EdNafLookupFrom_cc c25519EdNafLookupFrom_ccTable c25519EdNafLookupFrom_hints
  c25519EdNafLookupFrom_l2 c25519EdNafLookupFrom_lowerSoundWith
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 Fe51Tight Fe51Wide fe51ToFp fe51Bytes length_fe51Bytes fe51Add fe51Sub fe51MulSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point Ed51Valid ed51Bytes length_ed51Bytes Proj51Point Proj51Valid proj51Bytes length_proj51Bytes
  Completed51Point Completed51Valid completed51Bytes ProjNiels51 ProjNiels51Valid projNiels51Bytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSym projDoubleSpec edAddProjNielsSym edAddProjNielsSpec
  ProjNielsNafTable8 projNielsTableBytes nafLookup5FromSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  fe51EdD2 fe51EdD2_tight bv64_sub_add_eq bv64_zext32_trunc32_shr51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (
  lit_bias16_0 lit_bias16_k lit_mask51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  ed51Valid_to_proj51Valid bupd_uninit ptsTo_proj51_fields fe51Bytes_ptsTo16_eq
  ptsTo_ed51_fields ptsTo_completed51_fields completed51_as_ed51_valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase (
  roData_edD2_ent ed51Valid_onCurve ed51Valid_T_wide completed51Valid_wide
  edAsProjNiels_addXY_valid edSmul_one_eq edAdd_two_edSmul_naf
  bv64_mul160_succ ptsTo_projNiels51_10u128 ptsTo_z4_fe51_3le128 ptsTo_2u64_le128
  ptsTo_ed51_init_view ptsTo_ed51_u128_view ptsToUninit_160_4x40
  length_projNielsTableBytes projNielsTableBytes_singleton
  projNielsTable_split_last projNielsTable_rem_split projNielsTable_join_10u128
)

/-- Call-site byte offsets in `NafLookupTable5<ProjectiveNielsPoint>::from` (13 calls). -/
@[expose] def nafLookup5FromCallOffsets : List Nat :=
  [0xf0, 0x2cc, 0x2e0, 0x2f0, 0x300, 0x310, 0x32c, 0x340, 0x354, 0x364, 0x374, 0x44c, 0x4d0]

attribute [local irreducible]
  Ed51Valid Proj51Valid Completed51Valid ProjNiels51Valid ProjNielsNafTable8 edSmul edOnCurve

private abbrev nafAtom :=
  rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom

private theorem naf_relocs_mem :
    ∀ r ∈ nafAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ nafLookup5FromCallOffsets := by
  decide

private def fe51MulV4Spec (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51) : V4CallSpec SepProp where
  cc := 1
  pre args :=
    ⌜args = [.int .w64 pA, .int .w64 pB, .int .w64 dst] ∧
      Fe51Wide a ∧ Fe51Wide b ∧
      dst.toNat + 40 ≤ 2 ^ 64 ∧ pA.toNat + 40 ≤ 2 ^ 64 ∧ pB.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst 40 ∗ ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b)
  post _ rets :=
    ⌜rets = []⌝ ∗
    (sepExists fun out : Fe51 =>
      ⌜Fe51Tight out ∧ fe51ToFp out = VerifiedLibraries.Common.fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗
      ptsTo dst .full (fe51Bytes out)) ∗
    ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b)

private def projDoubleV4Spec (dst src : BitVec 64) (dIn : Dfrac) (p : Proj51Point) (Q : EdPoint) :
    V4CallSpec SepProp where
  cc := 2
  pre args :=
    ⌜args = [.int .w64 src, .int .w64 dst] ∧
      Proj51Valid p Q ∧ dst.toNat + 160 ≤ 2 ^ 64 ∧ src.toNat + 120 ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst 160 ∗ ptsTo src dIn (proj51Bytes p)
  post _ rets :=
    ⌜rets = []⌝ ∗
    (sepExists fun c : Completed51Point =>
      ⌜Completed51Valid c (edAdd Q Q)⌝ ∗ ptsTo dst .full (completed51Bytes c)) ∗
    ptsTo src dIn (proj51Bytes p)

private def edAddProjNielsV4Spec (dst sPtr oPtr : BitVec 64) (dS dO : Dfrac)
    (p : Ed51Point) (n : ProjNiels51) (Q R : EdPoint) : V4CallSpec SepProp where
  cc := 1
  pre args :=
    ⌜args = [.int .w64 sPtr, .int .w64 oPtr, .int .w64 dst] ∧
      Ed51Valid p Q ∧ ProjNiels51Valid n R ∧
      dst.toNat + 160 ≤ 2 ^ 64 ∧ sPtr.toNat + 160 ≤ 2 ^ 64 ∧ oPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst 160 ∗ ptsTo sPtr dS (ed51Bytes p) ∗ ptsTo oPtr dO (projNiels51Bytes n)
  post _ rets :=
    ⌜rets = []⌝ ∗
    (sepExists fun c : Completed51Point =>
      ⌜Completed51Valid c (edAdd Q R)⌝ ∗ ptsTo dst .full (completed51Bytes c)) ∗
    ptsTo sPtr dS (ed51Bytes p) ∗ ptsTo oPtr dO (projNiels51Bytes n)

private def memcpyV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 3
  pre args :=
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
      ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs
    | _ => ⌜False⌝
  post args rets :=
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 _] =>
      ⌜rets = [.int .w64 dst]⌝ ∗ ptsTo dst .full srcBs ∗ ptsTo src dq srcBs
    | _ => ⌜False⌝

private def nafLookup5FromV4Spec (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) : V4CallSpec SepProp where
  cc := 0
  pre args :=
    ⌜args = [.int .w64 outPtr, .int .w64 selfPtr] ∧
      Ed51Valid pt P ∧ outPtr.toNat + 1280 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 1280 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt)
  post _ rets :=
    ⌜rets = []⌝ ∗
    (sepExists fun ns : List ProjNiels51 =>
      ⌜ProjNielsNafTable8 ns P⌝ ∗ ptsTo outPtr .full (projNielsTableBytes ns)) ∗
    ptsTo selfPtr dqSelf (ed51Bytes pt)

private def nafSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id
  | 1 => pl.symAddr fe51MulSym
  | 2 => pl.symAddr projDoubleSym
  | 3 => pl.symAddr edAddProjNielsSym
  | 4 => pl.symAddr "memcpy"
  | 5 => pl.atomAddr nafAtom.id
  | _ => 0#64

private def nafStackOf : SymId → Nat
  | 1 => 576
  | 2 => 576
  | 3 => 576
  | 4 => 576
  | 5 => c25519EdNafLookupFrom_hints.frameSize + 576
  | _ => 0

private def nafExt (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := nafSymAddr pl
  callConvs := c25519EdNafLookupFrom_ccTable
  calls sym cc spec :=
    (sym = 1 ∧ cc = 1 ∧ ∃ dst pA pB dA dB a b, spec = fe51MulV4Spec dst pA pB dA dB a b) ∨
    (sym = 2 ∧ cc = 2 ∧ ∃ dst src dIn p Q, spec = projDoubleV4Spec dst src dIn p Q) ∨
    (sym = 3 ∧ cc = 1 ∧ ∃ dst sPtr oPtr dS dO p n Q R,
      spec = edAddProjNielsV4Spec dst sPtr oPtr dS dO p n Q R) ∨
    (sym = 4 ∧ cc = 3 ∧ ∃ dq srcBs, spec = memcpyV4Spec dq srcBs)
  callsInd _ _ _ := False

private def nafProg : MidProg :=
  MidProg.add MidProg.empty 5 { fn := c25519EdNafLookupFrom_l2, cc := 0 }

private theorem ab_slot_bnd64 {base : BitVec 64} {total off sz : Nat}
    (hb : base.toNat + total ≤ 2 ^ 64) (ho : off + sz ≤ total) (hpos : 0 < sz := by decide) :
    (base + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have := base.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ptsTo_2encodeLE64_u128 (p : BitVec 64) (lo hi : BitVec 64) :
    (ptsTo p .full (Val.encodeLE .w64 (.int .w64 lo)) ∗
     ptsTo (p + 8#64) .full (Val.encodeLE .w64 (.int .w64 hi))) =
    ptsToU128 p .full (hi ++ lo) :=
  ptsTo_2u64_le128 p .full lo hi

private theorem ptsTo_encodeLE64_fe51_3u128 (p : BitVec 64) (z4 : BitVec 64) (t : Fe51) :
    (ptsTo p .full (Val.encodeLE .w64 (.int .w64 z4)) ∗ ptsTo (p + 8#64) .full (fe51Bytes t)) =
    (ptsToU128 p .full (t.l0 ++ z4) ∗
     ptsToU128 (p + 16#64) .full (t.l2 ++ t.l1) ∗
     ptsToU128 (p + 32#64) .full (t.l4 ++ t.l3)) :=
  ptsTo_z4_fe51_3le128 p z4 t

private theorem ptsTo_encodeLE128_u128 (p : BitVec 64) (v : BitVec 128) :
    ptsTo p .full (Val.encodeLE .w128 (.v128 v)) = ptsToU128 p .full v := rfl

private theorem ptsTo_encodeLE64_u64 (p v : BitVec 64) :
    ptsTo p .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 p .full v := by
  rw [ProofLib.V4.Tactics.val_encodeLE_w64]; rfl

private theorem ptsToUninit_split (q : BitVec 64) (a b : Nat) (h : a + b ≤ 2 ^ 64 := by decide) :
    ptsToUninit q (a + b) = (ptsToUninit q a ∗ ptsToUninit (q + BitVec.ofNat 64 a) b) :=
  AtomSep.ptsToUninit_add h

private theorem ptsToUninit_160_10x16 (p : BitVec 64) :
    ptsToUninit p 160 =
    (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
     ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
     ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16 ∗ ptsToUninit (p + 128#64) 16 ∗
     ptsToUninit (p + 144#64) 16) := by
  have h1 := ptsToUninit_split p 16 144; have h2 := ptsToUninit_split (p + 16#64) 16 128
  have h3 := ptsToUninit_split (p + 32#64) 16 112; have h4 := ptsToUninit_split (p + 48#64) 16 96
  have h5 := ptsToUninit_split (p + 64#64) 16 80; have h6 := ptsToUninit_split (p + 80#64) 16 64
  have h7 := ptsToUninit_split (p + 96#64) 16 48; have h8 := ptsToUninit_split (p + 112#64) 16 32
  have h9 := ptsToUninit_split (p + 128#64) 16 16
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem ptsToUninit_1120_7x160 (p : BitVec 64) :
    ptsToUninit p 1120 =
    (ptsToUninit p 160 ∗ ptsToUninit (p + 160#64) 160 ∗ ptsToUninit (p + 320#64) 160 ∗
     ptsToUninit (p + 480#64) 160 ∗ ptsToUninit (p + 640#64) 160 ∗ ptsToUninit (p + 800#64) 160 ∗
     ptsToUninit (p + 960#64) 160) := by
  have h1 := ptsToUninit_split p 160 960; have h2 := ptsToUninit_split (p + 160#64) 160 800
  have h3 := ptsToUninit_split (p + 320#64) 160 640; have h4 := ptsToUninit_split (p + 480#64) 160 480
  have h5 := ptsToUninit_split (p + 640#64) 160 320; have h6 := ptsToUninit_split (p + 800#64) 160 160
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6; rw [h1, h2, h3, h4, h5, h6]

private theorem ptsToUninit_160_scratch (p : BitVec 64) :
    ptsToUninit p 160 =
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
     ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗
     ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 8 ∗ ptsToUninit (p + 64#64) 8 ∗
     ptsToUninit (p + 72#64) 8 ∗ ptsToUninit (p + 80#64) 16 ∗ ptsToUninit (p + 96#64) 16 ∗
     ptsToUninit (p + 112#64) 8 ∗ ptsToUninit (p + 120#64) 40) := by
  have s0 := ptsToUninit_split p 8 152; have s1 := ptsToUninit_split (p + 8#64) 8 144
  have s2 := ptsToUninit_split (p + 16#64) 8 136; have s3 := ptsToUninit_split (p + 24#64) 8 128
  have s4 := ptsToUninit_split (p + 32#64) 8 120; have s5 := ptsToUninit_split (p + 40#64) 8 112
  have s6 := ptsToUninit_split (p + 48#64) 8 104; have s7 := ptsToUninit_split (p + 56#64) 8 96
  have s8 := ptsToUninit_split (p + 64#64) 8 88; have s9 := ptsToUninit_split (p + 72#64) 8 80
  have s10 := ptsToUninit_split (p + 80#64) 16 64; have s11 := ptsToUninit_split (p + 96#64) 16 48
  have s12 := ptsToUninit_split (p + 112#64) 8 40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]

private theorem ptsToUninit_160_at_add160 (base : BitVec 64) :
    ptsToUninit (base + 160#64) 160 =
    (ptsToUninit (base + 160#64) 16 ∗ ptsToUninit (base + 176#64) 16 ∗
     ptsToUninit (base + 192#64) 16 ∗ ptsToUninit (base + 208#64) 16 ∗
     ptsToUninit (base + 224#64) 16 ∗ ptsToUninit (base + 240#64) 16 ∗
     ptsToUninit (base + 256#64) 16 ∗ ptsToUninit (base + 272#64) 16 ∗
     ptsToUninit (base + 288#64) 16 ∗ ptsToUninit (base + 304#64) 16) := by
  rw [ptsToUninit_160_10x16 (base + 160#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_projNiels51_10le128 (p : BitVec 64) (n : ProjNiels51) :
    (ptsTo p .full (Val.encodeLE .w128 (.v128 (n.Y_plus_X.l1 ++ n.Y_plus_X.l0))) ∗ ptsTo (p + 16#64) .full (Val.encodeLE .w128 (.v128 (n.Y_plus_X.l3 ++ n.Y_plus_X.l2))) ∗
     ptsTo (p + 32#64) .full (Val.encodeLE .w128 (.v128 (n.Y_minus_X.l0 ++ n.Y_plus_X.l4))) ∗ ptsTo (p + 48#64) .full (Val.encodeLE .w128 (.v128 (n.Y_minus_X.l2 ++ n.Y_minus_X.l1))) ∗
     ptsTo (p + 64#64) .full (Val.encodeLE .w128 (.v128 (n.Y_minus_X.l4 ++ n.Y_minus_X.l3))) ∗ ptsTo (p + 80#64) .full (Val.encodeLE .w128 (.v128 (n.Z.l1 ++ n.Z.l0))) ∗
     ptsTo (p + 96#64) .full (Val.encodeLE .w128 (.v128 (n.Z.l3 ++ n.Z.l2))) ∗ ptsTo (p + 112#64) .full (Val.encodeLE .w128 (.v128 (n.T2d.l0 ++ n.Z.l4))) ∗
     ptsTo (p + 128#64) .full (Val.encodeLE .w128 (.v128 (n.T2d.l2 ++ n.T2d.l1))) ∗ ptsTo (p + 144#64) .full (Val.encodeLE .w128 (.v128 (n.T2d.l4 ++ n.T2d.l3)))) =
    ptsTo p .full (projNiels51Bytes n) := by
  rw [ptsTo_projNiels51_10u128 p .full n]; rfl

private theorem ptsTo_projNiels51_10le128_at160 (base : BitVec 64) (n : ProjNiels51) :
    (ptsTo (base + 160#64) .full (Val.encodeLE .w128 (.v128 (n.Y_plus_X.l1 ++ n.Y_plus_X.l0))) ∗ ptsTo (base + 176#64) .full (Val.encodeLE .w128 (.v128 (n.Y_plus_X.l3 ++ n.Y_plus_X.l2))) ∗
     ptsTo (base + 192#64) .full (Val.encodeLE .w128 (.v128 (n.Y_minus_X.l0 ++ n.Y_plus_X.l4))) ∗ ptsTo (base + 208#64) .full (Val.encodeLE .w128 (.v128 (n.Y_minus_X.l2 ++ n.Y_minus_X.l1))) ∗
     ptsTo (base + 224#64) .full (Val.encodeLE .w128 (.v128 (n.Y_minus_X.l4 ++ n.Y_minus_X.l3))) ∗ ptsTo (base + 240#64) .full (Val.encodeLE .w128 (.v128 (n.Z.l1 ++ n.Z.l0))) ∗
     ptsTo (base + 256#64) .full (Val.encodeLE .w128 (.v128 (n.Z.l3 ++ n.Z.l2))) ∗ ptsTo (base + 272#64) .full (Val.encodeLE .w128 (.v128 (n.T2d.l0 ++ n.Z.l4))) ∗
     ptsTo (base + 288#64) .full (Val.encodeLE .w128 (.v128 (n.T2d.l2 ++ n.T2d.l1))) ∗ ptsTo (base + 304#64) .full (Val.encodeLE .w128 (.v128 (n.T2d.l4 ++ n.T2d.l3)))) =
    ptsTo (base + 160#64) .full (projNiels51Bytes n) := by
  rw [ptsTo_projNiels51_10u128 (base + 160#64) .full n]; simp only [ptsTo_encodeLE128_u128, BitVec.add_assoc, BitVec.reduceAdd]

private theorem projNielsTable_append_slot {p : BitVec 64} {ns : List ProjNiels51}
    (h1 : 1 ≤ ns.length) (h7 : ns.length ≤ 7) (nNext : ProjNiels51) :
    (ptsTo p .full (projNielsTableBytes ns.dropLast) ∗
     ptsTo (p + BitVec.ofNat 64 (160 * (ns.length - 1))) .full (projNiels51Bytes (ns[ns.length - 1]'(by omega))) ∗
     ptsTo (p + BitVec.ofNat 64 (160 * (ns.length - 1)) + 160#64) .full (projNiels51Bytes nNext)) =
    ptsTo p .full (projNielsTableBytes (ns ++ [nNext])) := by
  have hj := projNielsTable_join_10u128 (p := p) h1 h7 nNext; dsimp only at hj
  rw [ptsTo_projNiels51_10u128 (p + BitVec.ofNat 64 (160 * (ns.length - 1)) + 160#64) .full nNext]
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj ⊢; exact hj

private theorem ptsToUninit_1968_rejoin (p : BitVec 64) :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 16 ∗
     ptsToUninit (p + 32#64) 1280 ∗ ptsToUninit (p + 1312#64) 160 ∗
     ptsToUninit (p + 1472#64) 496) = ptsToUninit p 1968 := by
  have h1 := ptsToUninit_split p 8 1960; have h2 := ptsToUninit_split (p + 8#64) 8 1952
  have h3 := ptsToUninit_split (p + 16#64) 16 1936; have h4 := ptsToUninit_split (p + 32#64) 1280 656
  have h5 := ptsToUninit_split (p + 1312#64) 160 496
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5; rw [h1, h2, h3, h4, h5]

private theorem reclaim_projNiels51_10u128 (p : BitVec 64) (n : ProjNiels51) :
    (ptsToU128 p .full (n.Y_plus_X.l1 ++ n.Y_plus_X.l0) ∗ ptsToU128 (p + 16#64) .full (n.Y_plus_X.l3 ++ n.Y_plus_X.l2) ∗
     ptsToU128 (p + 32#64) .full (n.Y_minus_X.l0 ++ n.Y_plus_X.l4) ∗ ptsToU128 (p + 48#64) .full (n.Y_minus_X.l2 ++ n.Y_minus_X.l1) ∗
     ptsToU128 (p + 64#64) .full (n.Y_minus_X.l4 ++ n.Y_minus_X.l3) ∗ ptsToU128 (p + 80#64) .full (n.Z.l1 ++ n.Z.l0) ∗
     ptsToU128 (p + 96#64) .full (n.Z.l3 ++ n.Z.l2) ∗ ptsToU128 (p + 112#64) .full (n.T2d.l0 ++ n.Z.l4) ∗
     ptsToU128 (p + 128#64) .full (n.T2d.l2 ++ n.T2d.l1) ∗ ptsToU128 (p + 144#64) .full (n.T2d.l4 ++ n.T2d.l3)) ⊢
    |==> ptsToUninit p 160 := by
  rw [← ptsTo_projNiels51_10u128 p .full n]
  exact bupd_uninit p (projNiels51Bytes n) 160 (by simp [projNiels51Bytes, length_fe51Bytes])

private theorem reclaim_projNiels51_10le128 (p : BitVec 64) (n : ProjNiels51) :
    (ptsTo p .full (Val.encodeLE .w128 (.v128 (n.Y_plus_X.l1 ++ n.Y_plus_X.l0))) ∗ ptsTo (p + 16#64) .full (Val.encodeLE .w128 (.v128 (n.Y_plus_X.l3 ++ n.Y_plus_X.l2))) ∗
     ptsTo (p + 32#64) .full (Val.encodeLE .w128 (.v128 (n.Y_minus_X.l0 ++ n.Y_plus_X.l4))) ∗ ptsTo (p + 48#64) .full (Val.encodeLE .w128 (.v128 (n.Y_minus_X.l2 ++ n.Y_minus_X.l1))) ∗
     ptsTo (p + 64#64) .full (Val.encodeLE .w128 (.v128 (n.Y_minus_X.l4 ++ n.Y_minus_X.l3))) ∗ ptsTo (p + 80#64) .full (Val.encodeLE .w128 (.v128 (n.Z.l1 ++ n.Z.l0))) ∗
     ptsTo (p + 96#64) .full (Val.encodeLE .w128 (.v128 (n.Z.l3 ++ n.Z.l2))) ∗ ptsTo (p + 112#64) .full (Val.encodeLE .w128 (.v128 (n.T2d.l0 ++ n.Z.l4))) ∗
     ptsTo (p + 128#64) .full (Val.encodeLE .w128 (.v128 (n.T2d.l2 ++ n.T2d.l1))) ∗ ptsTo (p + 144#64) .full (Val.encodeLE .w128 (.v128 (n.T2d.l4 ++ n.T2d.l3)))) ⊢
    |==> ptsToUninit p 160 := reclaim_projNiels51_10u128 p n

private theorem bupd_step_frame {P A B F Q : SepProp}
    (hSplit : P ⊢ A ∗ F) (hUpd : A ⊢ |==> B) (hCont : (B ∗ F) ⊢ |==> Q) : P ⊢ |==> Q := by
  refine Entails.trans hSplit (Entails.trans (sepConj_mono_left F hUpd)
    (Entails.trans (AtomSep.bupd_frame_r _ _) ?_))
  simpa only [AtomSep.bupd_trans] using AtomSep.bupd_mono hCont

private theorem bupd_elim_wpOps_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {sym cc argVars rest env k} {P Q : SepProp}
    (hUpd : P ⊢ |==> Q)
    (hCont : Q ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
        .erased (nafExt pl) {} ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k) :
    P ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
      .erased (nafExt pl) {} ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  Entails.trans (Entails.trans hUpd (AtomSep.bupd_mono hCont))
    (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall nafProg (nafExt pl) {} ab (fun o _ => onExit o)
      sym cc argVars rest env k).1

private theorem fe51Sub_l0_eq (a b : Fe51) :
    ((a.l0 + 36028797018963664#64 - b.l0 &&& 2251799813685247#64) +
      BitVec.zeroExtend 64 (BitVec.truncate 32 ((a.l4 - b.l4 + 36028797018963952#64) >>> 51)) * 19#64) = (fe51Sub a b).l0 := by
  simp only [fe51Sub, Field51Base.fe51WeakReduce, lit_bias16_0, lit_bias16_k, lit_mask51, bv64_sub_add_eq, bv64_zext32_trunc32_shr51, BitVec.mul_comm]

private theorem fe51Sub_l1_eq (a b : Fe51) :
    ((a.l1 - b.l1 + 36028797018963952#64 &&& 2251799813685247#64) + (a.l0 + 36028797018963664#64 - b.l0) >>> 51) = (fe51Sub a b).l1 := by
  simp only [fe51Sub, Field51Base.fe51WeakReduce, lit_bias16_0, lit_bias16_k, lit_mask51, bv64_sub_add_eq]

private theorem fe51Sub_l2_eq (a b : Fe51) :
    ((a.l2 - b.l2 + 36028797018963952#64 &&& 2251799813685247#64) + (a.l1 - b.l1 + 36028797018963952#64) >>> 51) = (fe51Sub a b).l2 := by
  simp only [fe51Sub, Field51Base.fe51WeakReduce, lit_bias16_k, lit_mask51, bv64_sub_add_eq]

private theorem fe51Sub_l3_eq (a b : Fe51) :
    ((a.l3 - b.l3 + 36028797018963952#64 &&& 2251799813685247#64) + (a.l2 - b.l2 + 36028797018963952#64) >>> 51) = (fe51Sub a b).l3 := by
  simp only [fe51Sub, Field51Base.fe51WeakReduce, lit_bias16_k, lit_mask51, bv64_sub_add_eq]

private theorem fe51Sub_l4_eq (a b : Fe51) :
    ((a.l4 - b.l4 + 36028797018963952#64 &&& 2251799813685247#64) + (a.l3 - b.l3 + 36028797018963952#64) >>> 51) = (fe51Sub a b).l4 := by
  simp only [fe51Sub, Field51Base.fe51WeakReduce, lit_bias16_k, lit_mask51, bv64_sub_add_eq]

private theorem wpOps_load_u64 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {addrVar rest env k P F dq v} (a : BitVec 64)
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = a)
    (hPre : P ⊢ ptsToU64 a dq v ∗ F)
    (hCont : (ptsToU64 a dq v ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
        .erased (nafExt pl) {} ab (fun o _ => onExit o) rest (.int .w64 v :: env) k) :
    P ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
      .erased (nafExt pl) {} ab (fun o _ => onExit o) (.load .w64 addrVar :: rest) env k := by
  refine Entails.trans hPre ?_
  dsimp only [ptsToU64] at hCont ⊢
  exact ProofLib.Core.V5.wpOps_load_ptsTo_pulled_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
    (a := a) (dq := dq) (bs := AsmCore.leBytes64 v) rfl hAddr
    (by rw [← ProofLib.V4.Tactics.val_encodeLE_w64]; exact ProofLib.V4.Val.encodeLE_length .w64 (.int .w64 v))
    (by rwa [ProofLib.V4.Tactics.val_decodeLE_w64])

private theorem wpOps_load_u128 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {addrVar rest env k P F dq v} (a : BitVec 64)
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = a)
    (hPre : P ⊢ ptsToU128 a dq v ∗ F)
    (hCont : (ptsToU128 a dq v ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
        .erased (nafExt pl) {} ab (fun o _ => onExit o) rest (.v128 v :: env) k) :
    P ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
      .erased (nafExt pl) {} ab (fun o _ => onExit o) (.load .w128 addrVar :: rest) env k := by
  refine Entails.trans hPre ?_
  dsimp only [ptsToU128] at hCont ⊢
  exact ProofLib.Core.V5.wpOps_load_ptsTo_pulled_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
    (a := a) (dq := dq) (bs := AsmCore.leBytes128 v) rfl hAddr
    (by rw [← ProofLib.V4.Tactics.val_encodeLE_w128]; exact ProofLib.V4.Val.encodeLE_length .w128 (.v128 v))
    (by rwa [ProofLib.V4.Tactics.val_decodeLE_w128])

private theorem wpOps_load_u128_0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {rest env k P F a dq v}
    (hPre : P ⊢ ptsToU128 a dq v ∗ F)
    (hCont : (ptsToU128 a dq v ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
        .erased (nafExt pl) {} ab (fun o _ => onExit o) rest (.v128 v :: .int .w64 a :: env) k) :
    P ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
      .erased (nafExt pl) {} ab (fun o _ => onExit o) (.load .w128 0 :: rest) (.int .w64 a :: env) k :=
  wpOps_load_u128 a rfl hPre hCont

private theorem wpProgOps_call_fe51Mul {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {argVars rest env k P F}
    {dst pA pB : BitVec 64} {dA dB : Dfrac} {a b : Fe51}
    (ha : Fe51Wide a) (hb : Fe51Wide b)
    (hdst : dst.toNat + 40 ≤ 2 ^ 64) (hpA : pA.toNat + 40 ≤ 2 ^ 64) (hpB : pB.toNat + 40 ≤ 2 ^ 64)
    (hargs : ProofLib.V4.envGetList env argVars = [.int .w64 pA, .int .w64 pB, .int .w64 dst])
    (hpre : P ⊢ ptsToUninit dst 40 ∗ ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b) ∗ F)
    (hcont : ∀ out : Fe51, Fe51Tight out →
      fe51ToFp out = VerifiedLibraries.Common.fpMul (fe51ToFp a) (fe51ToFp b) →
      (ptsTo dst .full (fe51Bytes out) ∗ ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b) ∗ F) ⊢
        ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
          .erased (nafExt pl) {} ab (fun o _ => onExit o) rest env k) :
    P ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
      .erased (nafExt pl) {} ab (fun o _ => onExit o) (.call 1 1 argVars :: rest) env k := by
  refine arm64WpProgOps_call_ext (P := nafProg) (ext := nafExt pl) (F := F)
    (spec := fe51MulV4Spec dst pA pB dA dB a b) rfl (Or.inl ⟨rfl, rfl, dst, pA, pB, dA, dB, a, b, rfl⟩) ?_ ?_
  · rw [hargs]; dsimp only [fe51MulV4Spec]
    exact Entails.trans hpre (Entails.trans (by sep_perm)
      (sepConj_mono_left F (AtomSep.pure_sepConj_intro_left ⟨rfl, ha, hb, hdst, hpA, hpB⟩ Entails.rfl)))
  · intro rets; dsimp only [fe51MulV4Spec]
    refine Entails.trans (Q := ⌜rets = []⌝ ∗ (sepExists fun out : Fe51 =>
        ⌜Fe51Tight out ∧ fe51ToFp out = VerifiedLibraries.Common.fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗
        ptsTo dst .full (fe51Bytes out)) ∗ ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b) ∗ F) (by sep_perm) ?_
    apply AtomSep.pure_sepConj_elim_left; rintro rfl; rw [AtomSep.sepExists_sepConj_left]
    apply AtomSep.sepExists_elim; intro out
    refine Entails.trans (Q := ⌜Fe51Tight out ∧ fe51ToFp out = VerifiedLibraries.Common.fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗
      ptsTo dst .full (fe51Bytes out) ∗ ptsTo pA dA (fe51Bytes a) ∗ ptsTo pB dB (fe51Bytes b) ∗ F) (by sep_perm) ?_
    apply AtomSep.pure_sepConj_elim_left; rintro ⟨ht, hfp⟩; exact hcont out ht hfp

private theorem wpProgOps_call_projDouble {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {argVars rest env k P F}
    {dst src : BitVec 64} {dIn : Dfrac} {p : Proj51Point} {Q : EdPoint}
    (hp : Proj51Valid p Q) (hdst : dst.toNat + 160 ≤ 2 ^ 64) (hsrc : src.toNat + 120 ≤ 2 ^ 64)
    (hargs : ProofLib.V4.envGetList env argVars = [.int .w64 src, .int .w64 dst])
    (hpre : P ⊢ ptsToUninit dst 160 ∗ ptsTo src dIn (proj51Bytes p) ∗ F)
    (hcont : ∀ c : Completed51Point, Completed51Valid c (edAdd Q Q) →
      (ptsTo dst .full (completed51Bytes c) ∗ ptsTo src dIn (proj51Bytes p) ∗ F) ⊢
        ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
          .erased (nafExt pl) {} ab (fun o _ => onExit o) rest env k) :
    P ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
      .erased (nafExt pl) {} ab (fun o _ => onExit o) (.call 2 2 argVars :: rest) env k := by
  refine arm64WpProgOps_call_ext (P := nafProg) (ext := nafExt pl) (F := F)
    (spec := projDoubleV4Spec dst src dIn p Q) rfl (Or.inr (Or.inl ⟨rfl, rfl, dst, src, dIn, p, Q, rfl⟩)) ?_ ?_
  · rw [hargs]; dsimp only [projDoubleV4Spec]
    exact Entails.trans hpre (Entails.trans (by sep_perm)
      (sepConj_mono_left F (AtomSep.pure_sepConj_intro_left ⟨rfl, hp, hdst, hsrc⟩ Entails.rfl)))
  · intro rets; dsimp only [projDoubleV4Spec]
    refine Entails.trans (Q := ⌜rets = []⌝ ∗ (sepExists fun c : Completed51Point =>
        ⌜Completed51Valid c (edAdd Q Q)⌝ ∗ ptsTo dst .full (completed51Bytes c)) ∗
      ptsTo src dIn (proj51Bytes p) ∗ F) (by sep_perm) ?_
    apply AtomSep.pure_sepConj_elim_left; rintro rfl; rw [AtomSep.sepExists_sepConj_left]
    apply AtomSep.sepExists_elim; intro c
    refine Entails.trans (Q := ⌜Completed51Valid c (edAdd Q Q)⌝ ∗
      ptsTo dst .full (completed51Bytes c) ∗ ptsTo src dIn (proj51Bytes p) ∗ F) (by sep_perm) ?_
    apply AtomSep.pure_sepConj_elim_left; intro hc; exact hcont c hc

private theorem wpProgOps_call_edAddProjNiels {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {argVars rest env k P F}
    {dst sPtr oPtr : BitVec 64} {dS dO : Dfrac} {p : Ed51Point} {n : ProjNiels51} {Q R : EdPoint}
    (hp : Ed51Valid p Q) (hn : ProjNiels51Valid n R)
    (hdst : dst.toNat + 160 ≤ 2 ^ 64) (hs : sPtr.toNat + 160 ≤ 2 ^ 64) (ho : oPtr.toNat + 160 ≤ 2 ^ 64)
    (hargs : ProofLib.V4.envGetList env argVars = [.int .w64 sPtr, .int .w64 oPtr, .int .w64 dst])
    (hpre : P ⊢ ptsToUninit dst 160 ∗ ptsTo sPtr dS (ed51Bytes p) ∗ ptsTo oPtr dO (projNiels51Bytes n) ∗ F)
    (hcont : ∀ c : Completed51Point, Completed51Valid c (edAdd Q R) →
      (ptsTo dst .full (completed51Bytes c) ∗ ptsTo sPtr dS (ed51Bytes p) ∗ ptsTo oPtr dO (projNiels51Bytes n) ∗ F) ⊢
        ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
          .erased (nafExt pl) {} ab (fun o _ => onExit o) rest env k) :
    P ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
      .erased (nafExt pl) {} ab (fun o _ => onExit o) (.call 3 1 argVars :: rest) env k := by
  refine arm64WpProgOps_call_ext (P := nafProg) (ext := nafExt pl) (F := F)
    (spec := edAddProjNielsV4Spec dst sPtr oPtr dS dO p n Q R)
    rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dst, sPtr, oPtr, dS, dO, p, n, Q, R, rfl⟩))) ?_ ?_
  · rw [hargs]; dsimp only [edAddProjNielsV4Spec]
    exact Entails.trans hpre (Entails.trans (by sep_perm)
      (sepConj_mono_left F (AtomSep.pure_sepConj_intro_left ⟨rfl, hp, hn, hdst, hs, ho⟩ Entails.rfl)))
  · intro rets; dsimp only [edAddProjNielsV4Spec]
    refine Entails.trans (Q := ⌜rets = []⌝ ∗ (sepExists fun c : Completed51Point =>
        ⌜Completed51Valid c (edAdd Q R)⌝ ∗ ptsTo dst .full (completed51Bytes c)) ∗
      ptsTo sPtr dS (ed51Bytes p) ∗ ptsTo oPtr dO (projNiels51Bytes n) ∗ F) (by sep_perm) ?_
    apply AtomSep.pure_sepConj_elim_left; rintro rfl; rw [AtomSep.sepExists_sepConj_left]
    apply AtomSep.sepExists_elim; intro c
    refine Entails.trans (Q := ⌜Completed51Valid c (edAdd Q R)⌝ ∗
      ptsTo dst .full (completed51Bytes c) ∗ ptsTo sPtr dS (ed51Bytes p) ∗ ptsTo oPtr dO (projNiels51Bytes n) ∗ F)
      (by sep_perm) ?_
    apply AtomSep.pure_sepConj_elim_left; intro hc; exact hcont c hc

private theorem wpProgOps_call_memcpy1280 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ab : AllocaId → BitVec 64} {argVars rest env k P F} {dst src : BitVec 64} {ns8 : List ProjNiels51}
    (h8 : ns8.length = 8) (hdst : dst.toNat + 1280 ≤ 2 ^ 64) (hsrc : src.toNat + 1280 ≤ 2 ^ 64)
    (hargs : ProofLib.V4.envGetList env argVars = [.int .w64 dst, .int .w64 src, .int .w64 1280#64])
    (hpre : P ⊢ ptsToUninit dst 1280 ∗ ptsTo src .full (projNielsTableBytes ns8) ∗ F)
    (hcont : (ptsTo dst .full (projNielsTableBytes ns8) ∗ ptsTo src .full (projNielsTableBytes ns8) ∗ F) ⊢
      ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
        .erased (nafExt pl) {} ab (fun o _ => onExit o) rest (.int .w64 dst :: env) k) :
    P ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
      .erased (nafExt pl) {} ab (fun o _ => onExit o) (.call 4 3 argVars :: rest) env k := by
  refine arm64WpProgOps_call_ext (P := nafProg) (ext := nafExt pl) (F := F)
    (spec := memcpyV4Spec .full (projNielsTableBytes ns8))
    rfl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, .full, projNielsTableBytes ns8, rfl⟩))) ?_ ?_
  · rw [hargs]; dsimp only [memcpyV4Spec]
    have hlen : (projNielsTableBytes ns8).length = (1280#64 : BitVec 64).toNat := by
      rw [length_projNielsTableBytes, h8]; rfl
    exact Entails.trans hpre (Entails.trans (by sep_perm)
      (sepConj_mono_left F (AtomSep.pure_sepConj_intro_left ⟨hlen, hdst, hsrc⟩ Entails.rfl)))
  · intro rets; rw [hargs]; dsimp only [memcpyV4Spec]
    refine Entails.trans (Q := ⌜rets = [.int .w64 dst]⌝ ∗
      ptsTo dst .full (projNielsTableBytes ns8) ∗ ptsTo src .full (projNielsTableBytes ns8) ∗ F) (by sep_perm) ?_
    apply AtomSep.pure_sepConj_elim_left; rintro rfl; exact hcont

private def nafLoopInv (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt pt2 : Ed51Point) (P : EdPoint)
    (m : Nat) (idx : BitVec 64) : SepProp :=
  sepExists fun ns : List ProjNiels51 =>
    ⌜1 ≤ ns.length ∧ ns.length ≤ 7 ∧ m = 7 - ns.length ∧
      idx = BitVec.ofNat 64 (160 * (ns.length - 1)) ∧
      ∀ j (hj : j < ns.length), ProjNiels51Valid ns[j] (edSmul (2 * j + 1) P)⌝ ∗
    ptsToUninit (ab 0) 8 ∗
    ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 outPtr) ∗
    ptsToUninit (ab 0 + 16#64) 16 ∗
    ptsTo (ab 0 + 32#64) .full (projNielsTableBytes ns) ∗
    ptsToUninit (ab 0 + 32#64 + BitVec.ofNat 64 (160 * ns.length)) (160 * (8 - ns.length)) ∗
    ptsTo (ab 0 + 1312#64) .full (ed51Bytes pt2) ∗
    ptsToUninit (ab 0 + 1472#64) 496 ∗
    ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id) .discarded (fe51Bytes fe51EdD2) ∗
    ptsToUninit outPtr 1280 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt)

private theorem naf_blk4_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ab : AllocaId → BitVec 64) (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt pt2 : Ed51Point) (P : EdPoint) (hP : edOnCurve P = true) (hpt2 : Ed51Valid pt2 (edAdd P P))
    (hout_bnd : outPtr.toNat + 1280 ≤ 2 ^ 64)
    (hd2_bnd : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id).toNat + 40 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 1968 ≤ 2 ^ 64)
    (Qpost : List Val → SepProp)
    (hQ : Qpost [] = |==> ((⌜(ab 0).toNat + 1968 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1968 ∗ emp) ∗
      ⌜([] : List Val) = []⌝ ∗
      (sepExists fun ns : List ProjNiels51 =>
        ⌜ProjNielsNafTable8 ns P⌝ ∗ ptsTo outPtr .full (projNielsTableBytes ns)) ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt)))
    (m : Nat) (idx : BitVec 64) :
    (|==> nafLoopInv pl ab outPtr selfPtr dqSelf pt pt2 P m idx) ⊢
      wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
        .erased (nafExt pl) {} c25519EdNafLookupFrom_l2 ab Qpost Qpost (fun o _ => onExit o) 4
        [.int .w64 idx, .int .w64 (ab 0 + 1968#64)] := by
  induction m using Nat.strongRecOn generalizing idx with
  | _ n ih =>
    prog_enter
    prog_steps 1
    refine bupd_elim_wpOps_call Entails.rfl ?_
    dsimp only [nafLoopInv]
    apply AtomSep.sepExists_elim; intro ns
    apply AtomSep.pure_sepConj_elim_left; rintro ⟨hge1, hle7, rfl, rfl, hvalid⟩
    have hsplit := projNielsTable_split_last (p := ab 0 + 32#64) hge1 hle7
    have hrem := projNielsTable_rem_split (p := ab 0 + 32#64) hge1 hle7
    dsimp only at hsplit hrem
    have h16 : ptsToUninit (ab 0 + 16#64) 16 = (ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8) := by
      have s := ptsToUninit_split (ab 0 + 16#64) 8 8; simp only [BitVec.add_assoc, BitVec.reduceAdd] at s; exact s
    have h496 : ptsToUninit (ab 0 + 1472#64) 496 =
        (ptsToUninit (ab 0 + 1472#64) 160 ∗ ptsToUninit (ab 0 + 1632#64) 160 ∗
         ptsToUninit (ab 0 + 1792#64) 160 ∗ ptsToUninit (ab 0 + 1952#64) 16) := by
      have s1 := ptsToUninit_split (ab 0 + 1472#64) 160 336; have s2 := ptsToUninit_split (ab 0 + 1632#64) 160 176
      have s3 := ptsToUninit_split (ab 0 + 1792#64) 160 16; simp only [BitVec.add_assoc, BitVec.reduceAdd] at s1 s2 s3; rw [s1, s2, s3]
    have h160n := ptsToUninit_160_scratch (ab 0 + 1472#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h160n
    sep_rw [h16, h496, h160n, hsplit, hrem]
    have hslot_k_bnd : (ab 0 + 32#64 + BitVec.ofNat 64 (160 * (ns.length - 1))).toNat + 160 ≤ 2 ^ 64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ab_slot_bnd64 hab_bnd (by omega)
    apply wpProgOps_call_edAddProjNiels hpt2 (hvalid (ns.length - 1) (by omega))
      (ab_slot_bnd64 hab_bnd (off := 1792) (sz := 160) (by decide)) (ab_slot_bnd64 hab_bnd (off := 1312) (sz := 160) (by decide)) hslot_k_bnd
      (hargs := by simp only [ProofLib.V4.envGetList]; rfl) (hpre := by sep_frame; exact Entails.rfl)
    intro c hc; rw [edAdd_two_edSmul_naf hP (ns.length - 1) (by omega)] at hc
    have ⟨hcX, hcY, hcZ, hcT⟩ := completed51Valid_wide hc
    have hc_f := ptsTo_completed51_fields (ab 0 + 1792#64) .full c; have hu_f := ptsToUninit_160_4x40 (ab 0 + 1632#64)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hc_f hu_f; sep_rw [hc_f, hu_f]; prog_steps_block
    apply wpProgOps_call_fe51Mul hcX hcT
      (ab_slot_bnd64 hab_bnd (off := 1632) (sz := 40) (by decide)) (ab_slot_bnd64 hab_bnd (off := 1792) (sz := 40) (by decide))
      (ab_slot_bnd64 hab_bnd (off := 1912) (sz := 40) (by decide)) (hargs := rfl) (hpre := by sep_frame; exact Entails.rfl)
    intro X' hXt hX; prog_steps_block
    apply wpProgOps_call_fe51Mul hcY hcZ
      (ab_slot_bnd64 hab_bnd (off := 1672) (sz := 40) (by decide)) (ab_slot_bnd64 hab_bnd (off := 1832) (sz := 40) (by decide))
      (ab_slot_bnd64 hab_bnd (off := 1872) (sz := 40) (by decide)) (hargs := rfl) (hpre := by sep_frame; exact Entails.rfl)
    intro Y' hYt hY; prog_steps_block
    apply wpProgOps_call_fe51Mul hcZ hcT
      (ab_slot_bnd64 hab_bnd (off := 1712) (sz := 40) (by decide)) (ab_slot_bnd64 hab_bnd (off := 1872) (sz := 40) (by decide))
      (ab_slot_bnd64 hab_bnd (off := 1912) (sz := 40) (by decide)) (hargs := rfl) (hpre := by sep_frame; exact Entails.rfl)
    intro Z' hZt hZ; prog_steps_block
    apply wpProgOps_call_fe51Mul hcX hcY
      (ab_slot_bnd64 hab_bnd (off := 1752) (sz := 40) (by decide)) (ab_slot_bnd64 hab_bnd (off := 1792) (sz := 40) (by decide))
      (ab_slot_bnd64 hab_bnd (off := 1832) (sz := 40) (by decide)) (hargs := rfl) (hpre := by sep_frame; exact Entails.rfl)
    intro T' hTt hT
    let ed' : Ed51Point := ⟨X', Y', Z', T'⟩
    have hed' : Ed51Valid ed' (edSmul (2 * ((ns.length - 1) + 1) + 1) P) :=
      completed51_as_ed51_valid hc hXt hX hYt hY hZt hZ hTt hT
    have hcomp_eq := (ptsTo_completed51_fields (ab 0 + 1792#64) .full c).symm
    have hed_eq := (ptsTo_ed51_fields (ab 0 + 1632#64) .full ed').symm
    have hed_v := ptsTo_ed51_init_view (ab 0 + 1632#64) .full ed'
    simp only [ed', BitVec.add_assoc, BitVec.reduceAdd] at hcomp_eq hed_eq hed_v
    sep_rw [hcomp_eq, hed_eq, hed_v]
    prog_steps 1; refine wpOps_load_u64 (ab 0 + 1632#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 1; refine wpOps_load_u64 (ab 0 + 1680#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 1; refine wpOps_load_u128 (ab 0 + 1712#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 1; refine wpOps_load_u128 (ab 0 + 1728#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 1; refine wpOps_load_u64 (ab 0 + 1672#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 1; refine wpOps_load_u64 (ab 0 + 1640#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 1; refine wpOps_load_u64 (ab 0 + 1704#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 1; refine wpOps_load_u64 (ab 0 + 1664#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 1; refine wpOps_load_u64 (ab 0 + 1688#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 1; refine wpOps_load_u64 (ab 0 + 1648#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 3; refine wpOps_load_u64 (ab 0 + 1696#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 3; refine wpOps_load_u64 (ab 0 + 1656#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 4; refine wpOps_load_u64 (ab 0 + 1744#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps_block
    apply wpProgOps_call_fe51Mul (ed51Valid_T_wide hed') fe51EdD2_tight.toWide
      (ab_slot_bnd64 hab_bnd (off := 1592) (sz := 40) (by decide))
      (ab_slot_bnd64 hab_bnd (off := 1752) (sz := 40) (by decide)) hd2_bnd
      (hargs := by simp only [ProofLib.V4.envGetList]; rfl)
      (hpre := by sep_frame; exact Entails.rfl)
    intro T2d' hT2d'_t hT2d'_fp
    let nNext : ProjNiels51 := ⟨fe51Add ed'.X ed'.Y, fe51Sub ed'.Y ed'.X, ed'.Z, T2d'⟩
    have hnNext : ProjNiels51Valid nNext (edSmul (2 * ((ns.length - 1) + 1) + 1) P) :=
      edAsProjNiels_addXY_valid hed' hT2d'_t hT2d'_fp
    have hpack3 := ptsTo_encodeLE64_fe51_3u128 (ab 0 + 1584#64) ed'.Z.l4 T2d'
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack3
    sep_rw [← hed_v, hpack3,
      ptsTo_encodeLE128_u128 (ab 0 + 1552#64), ptsTo_encodeLE128_u128 (ab 0 + 1568#64),
      ptsTo_encodeLE64_u64 (ab 0 + 16#64), ptsTo_encodeLE64_u64 (ab 0 + 24#64),
      ptsToUninit_160_at_add160 (ab 0 + 32#64 + BitVec.ofNat 64 (160 * (ns.length - 1)))]
    prog_steps 1; refine wpOps_load_u64 (ab 0 + 16#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 1; refine wpOps_load_u64 (ab 0 + 24#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 1; refine wpOps_load_u128 (ab 0 + 1568#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 1; refine wpOps_load_u128 (ab 0 + 1584#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 1; refine wpOps_load_u128 (ab 0 + 1600#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 7; refine wpOps_load_u128 (ab 0 + 1616#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 7
    have hp0 := ptsTo_2encodeLE64_u128 (ab 0 + 1472#64)
    have hp1 := ptsTo_2encodeLE64_u128 (ab 0 + 1488#64)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp0 hp1
    sep_rw [hp0, hp1]
    conv =>
      lhs
      simp only [BitVec.add_comm ed'.Y.l0 ed'.X.l0, BitVec.add_comm ed'.Y.l1 ed'.X.l1,
        BitVec.add_comm ed'.Y.l2 ed'.X.l2, BitVec.add_comm ed'.Y.l3 ed'.X.l3,
        BitVec.add_comm ed'.Y.l4 ed'.X.l4]
    refine wpOps_load_u128 (ab 0 + 1472#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 5; refine wpOps_load_u128 (ab 0 + 1488#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 1; refine wpOps_load_u128 (ab 0 + 1552#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 9
    have hp4 := ptsTo_2encodeLE64_u128 (ab 0 + 1536#64)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp4
    sep_rw [hp4]
    conv => lhs; simp only [fe51Sub_l3_eq, fe51Sub_l4_eq]
    refine wpOps_load_u128 (ab 0 + 1536#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 9
    have hp2 := ptsTo_2encodeLE64_u128 (ab 0 + 1504#64)
    have hp3 := ptsTo_2encodeLE64_u128 (ab 0 + 1520#64)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp2 hp3
    sep_rw [hp2, hp3]
    conv =>
      lhs
      simp only [fe51Sub_l0_eq, fe51Sub_l1_eq, fe51Sub_l2_eq,
        BitVec.add_comm ed'.Y.l4 ed'.X.l4]
    refine wpOps_load_u128 (ab 0 + 1520#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 5; refine wpOps_load_u128 (ab 0 + 1504#64) rfl (by sep_frame; exact Entails.rfl) ?_
    prog_steps 6
    have hfold_n := ptsTo_projNiels51_10le128_at160
      (ab 0 + 32#64 + BitVec.ofNat 64 (160 * (ns.length - 1))) nNext
    dsimp only [nNext, fe51Add] at hfold_n
    sep_rw [hfold_n, projNielsTable_append_slot hge1 hle7 nNext]
    have hns'_len : (ns ++ [nNext]).length = ns.length + 1 := by simp
    have hvalid' : ∀ j (hj : j < (ns ++ [nNext]).length),
        ProjNiels51Valid (ns ++ [nNext])[j] (edSmul (2 * j + 1) P) := fun j hj => by
      by_cases hlt : j < ns.length
      · simpa [List.getElem_append_left hlt] using hvalid j hlt
      · have hj_eq : j = ns.length := by simp at hj; omega
        subst hj_eq
        simpa [List.getElem_append_right (Nat.le_refl _),
          show ns.length - 1 + 1 = ns.length by omega] using hnNext
    split
    · rename_i hbr
      have hlt7 : ns.length < 7 := by
        by_cases h : ns.length < 7
        · exact h
        · have h7 : ns.length = 7 := by omega
          simp [h7] at hbr
      have hidx' : BitVec.ofNat 64 (160 * (ns.length - 1)) + 160#64 =
          BitVec.ofNat 64 (160 * ((ns ++ [nNext]).length - 1)) := by
        rw [hns'_len, bv64_mul160_succ]; congr 2; omega
      rw [hidx']
      refine Entails.trans ?_
        (ih (7 - (ns ++ [nNext]).length) (by omega) (BitVec.ofNat 64 (160 * ((ns ++ [nNext]).length - 1))))
      refine bupd_step_frame (by sep_frame; exact Entails.rfl) (AtomSep.ptsToU64_to_uninit (ab 0 + 16#64) _) ?_
      refine bupd_step_frame (by sep_frame; exact Entails.rfl) (AtomSep.ptsToU64_to_uninit (ab 0 + 24#64) _) ?_
      have hrec_n := reclaim_projNiels51_10u128 (ab 0 + 1472#64) nNext
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrec_n; dsimp only [nNext, fe51Add] at hrec_n
      refine bupd_step_frame (by sep_frame; exact Entails.rfl) hrec_n ?_
      refine bupd_step_frame (by sep_frame; exact Entails.rfl) (bupd_uninit (ab 0 + 1632#64) (ed51Bytes ed') 160 (length_ed51Bytes ed')) ?_
      refine bupd_step_frame (by sep_frame; exact Entails.rfl) (bupd_uninit (ab 0 + 1792#64) (completed51Bytes c) 160 (by simp [completed51Bytes, length_fe51Bytes])) ?_
      sep_rw [← h16, ← h496]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      dsimp only [nafLoopInv]
      refine Entails.trans ?_ (AtomSep.sepExists_intro _ (ns ++ [nNext]))
      refine Entails.trans ?_ (AtomSep.pure_sepConj_intro_left ⟨by omega, by omega, rfl, rfl, hvalid'⟩ Entails.rfl)
      simp only [hns'_len]; sep_cancel
    · rename_i hbr
      have hlen7 : ns.length = 7 := by
        by_cases h : ns.length = 7
        · exact h
        · have : ns.length = 1 ∨ ns.length = 2 ∨ ns.length = 3 ∨ ns.length = 4 ∨ ns.length = 5 ∨ ns.length = 6 := by omega
          rcases this with h | h | h | h | h | h <;> simp [h] at hbr
      let ns8 := ns ++ [nNext]
      have hns8_len : ns8.length = 8 := by simp [ns8, hlen7]
      have htab8 : ProjNielsNafTable8 ns8 P := by
        unfold ProjNielsNafTable8; refine ⟨hns8_len, fun j hj => ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hvalid' j (by omega)
      prog_enter; prog_steps 1
      have h8 : ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 outPtr) = ptsToU64 (ab 0 + 8#64) .full outPtr := rfl
      sep_rw [h8]
      refine wpOps_load_u64 (ab 0 + 8#64) rfl (by sep_frame; exact Entails.rfl) ?_
      prog_steps 1
      apply wpProgOps_call_memcpy1280 hns8_len hout_bnd
        (ab_slot_bnd64 hab_bnd (off := 32) (sz := 1280) (by decide)) (hargs := rfl) (hpre := by sep_frame; exact Entails.rfl)
      prog_steps 2; rw [hQ]; change _ ⊢ _
      refine bupd_step_frame (by sep_frame; exact Entails.rfl) (AtomSep.ptsToU64_to_uninit (ab 0 + 8#64) outPtr) ?_
      refine bupd_step_frame (by sep_frame; exact Entails.rfl) (AtomSep.ptsToU64_to_uninit (ab 0 + 16#64) _) ?_
      refine bupd_step_frame (by sep_frame; exact Entails.rfl) (AtomSep.ptsToU64_to_uninit (ab 0 + 24#64) _) ?_
      refine bupd_step_frame (by sep_frame; exact Entails.rfl) (bupd_uninit (ab 0 + 32#64) (projNielsTableBytes ns8) 1280 (by rw [length_projNielsTableBytes, hns8_len])) ?_
      refine bupd_step_frame (by sep_frame; exact Entails.rfl) (bupd_uninit (ab 0 + 1312#64) (ed51Bytes pt2) 160 (length_ed51Bytes pt2)) ?_
      have hrec_n := reclaim_projNiels51_10u128 (ab 0 + 1472#64) nNext
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrec_n; dsimp only [nNext, fe51Add] at hrec_n
      refine bupd_step_frame (by sep_frame; exact Entails.rfl) hrec_n ?_
      refine bupd_step_frame (by sep_frame; exact Entails.rfl) (bupd_uninit (ab 0 + 1632#64) (ed51Bytes ed') 160 (length_ed51Bytes ed')) ?_
      refine bupd_step_frame (by sep_frame; exact Entails.rfl) (bupd_uninit (ab 0 + 1792#64) (completed51Bytes c) 160 (by simp [completed51Bytes, length_fe51Bytes])) ?_
      sep_rw [← h16, ← h496, ptsToUninit_1968_rejoin (ab 0)]
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      have hex : ptsTo outPtr .full (projNielsTableBytes ns8) ⊢
          (sepExists fun ns : List ProjNiels51 => ⌜ProjNielsNafTable8 ns P⌝ ∗ ptsTo outPtr .full (projNielsTableBytes ns)) :=
        Entails.trans (AtomSep.pure_sepConj_intro_left htab8 Entails.rfl)
          (AtomSep.sepExists_intro (fun ns => ⌜ProjNielsNafTable8 ns P⌝ ∗ ptsTo outPtr .full (projNielsTableBytes ns)) ns8)
      refine Entails.trans ?_ (sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hab_bnd Entails.rfl))
      refine Entails.trans ?_ (sepConj_mono_right _ (AtomSep.pure_sepConj_intro_left rfl Entails.rfl))
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ hex))
      sep_cancel

private theorem naf_init_and_double {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ab : AllocaId → BitVec 64) (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (hpt : Ed51Valid pt P)
    (hout_bnd : outPtr.toNat + 1280 ≤ 2 ^ 64)
    (hd2_bnd : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id).toNat + 40 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 1968 ≤ 2 ^ 64)
    (n0 : ProjNiels51) (hn0 : ProjNiels51Valid n0 P)
    (Qpost : List Val → SepProp)
    (hQ : Qpost [] = |==> ((⌜(ab 0).toNat + 1968 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1968 ∗ emp) ∗
      ⌜([] : List Val) = []⌝ ∗
      (sepExists fun ns : List ProjNiels51 =>
        ⌜ProjNielsNafTable8 ns P⌝ ∗ ptsTo outPtr .full (projNielsTableBytes ns)) ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt))) :
    (ptsToU64 (ab 0) .full n0.Y_plus_X.l3 ∗ ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 outPtr) ∗
      ptsToU64 (ab 0 + 16#64) .full n0.Y_plus_X.l2 ∗ ptsToU64 (ab 0 + 24#64) .full n0.Y_plus_X.l1 ∗
      ptsToUninit (ab 0 + 32#64) 1280 ∗ ptsToUninit (ab 0 + 1312#64) 160 ∗ ptsToUninit (ab 0 + 1472#64) 160 ∗
      ptsToUninit (ab 0 + 1632#64) 32 ∗ ptsToUninit (ab 0 + 1664#64) 8 ∗ ptsToUninit (ab 0 + 1672#64) 32 ∗
      ptsToUninit (ab 0 + 1704#64) 8 ∗ ptsToUninit (ab 0 + 1712#64) 32 ∗ ptsToUninit (ab 0 + 1744#64) 8 ∗
      ptsToUninit (ab 0 + 1752#64) 40 ∗
      ptsToUninit (ab 0 + 1792#64) 8 ∗ ptsToUninit (ab 0 + 1800#64) 8 ∗ ptsToUninit (ab 0 + 1808#64) 8 ∗ ptsToUninit (ab 0 + 1816#64) 8 ∗
      ptsToUninit (ab 0 + 1824#64) 8 ∗ ptsToUninit (ab 0 + 1832#64) 8 ∗ ptsToUninit (ab 0 + 1840#64) 8 ∗ ptsToUninit (ab 0 + 1848#64) 8 ∗
      ptsToUninit (ab 0 + 1856#64) 8 ∗ ptsToUninit (ab 0 + 1864#64) 8 ∗
      ptsToU128 (ab 0 + 1872#64) .full (n0.Z.l1 ++ n0.Z.l0) ∗ ptsToU128 (ab 0 + 1888#64) .full (n0.Z.l3 ++ n0.Z.l2) ∗
      ptsToU128 (ab 0 + 1904#64) .full (n0.T2d.l0 ++ n0.Z.l4) ∗ ptsToU128 (ab 0 + 1920#64) .full (n0.T2d.l2 ++ n0.T2d.l1) ∗
      ptsToU128 (ab 0 + 1936#64) .full (n0.T2d.l4 ++ n0.T2d.l3) ∗ ptsToUninit (ab 0 + 1952#64) 16 ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id) .discarded (fe51Bytes fe51EdD2) ∗
      ptsToUninit outPtr 1280 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt)) ⊢
      wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
        .erased (nafExt pl) {} c25519EdNafLookupFrom_l2 ab Qpost Qpost (fun o _ => onExit o) 1
        [.int .w64 (ab 0 + 1632#64), .int .w64 n0.Y_plus_X.l1, .int .w64 n0.Y_plus_X.l2,
         .int .w64 n0.Y_minus_X.l2, .int .w64 (ab 0 + 1792#64), .int .w64 selfPtr,
         .int .w64 n0.Y_minus_X.l0, .int .w64 (ab 0 + 1632#64), .int .w64 n0.Y_minus_X.l1,
         .int .w64 n0.Y_plus_X.l0, .int .w64 n0.Y_minus_X.l4, .int .w64 n0.Y_minus_X.l3,
         .int .w64 n0.Y_plus_X.l4, .int .w64 (ab 0 + 1968#64),
         .v128 (n0.Z.l3 ++ n0.Z.l2), .v128 (n0.T2d.l0 ++ n0.Z.l4)] := by
  have h1280_0 : ptsToUninit (ab 0 + 32#64) 1280 = (ptsToUninit (ab 0 + 32#64) 160 ∗ ptsToUninit (ab 0 + 192#64) 1120) := by
    have s := ptsToUninit_split (ab 0 + 32#64) 160 1120; simp only [BitVec.add_assoc, BitVec.reduceAdd] at s; exact s
  have hslot0 := ptsToUninit_160_10x16 (ab 0 + 32#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at hslot0
  have hself_u := ptsTo_ed51_u128_view selfPtr dqSelf pt; sep_rw [h1280_0, hslot0, hself_u]
  prog_enter
  prog_steps 1; refine wpOps_load_u64 (ab 0) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 1; refine wpOps_load_u128 (ab 0 + 1904#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 1; refine wpOps_load_u128 (ab 0 + 1920#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 9; refine wpOps_load_u128 (ab 0 + 1936#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 5; refine wpOps_load_u64 (selfPtr + 32#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 5; refine wpOps_load_u64 (selfPtr + 112#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 5; refine wpOps_load_u128 (ab 0 + 1920#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 1; refine wpOps_load_u128 (ab 0 + 1936#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 5
  have hp0 := ptsTo_2encodeLE64_u128 (ab 0 + 1792#64); have hp1 := ptsTo_2encodeLE64_u128 (ab 0 + 1808#64)
  have hp2 := ptsTo_2encodeLE64_u128 (ab 0 + 1824#64); have hp3 := ptsTo_2encodeLE64_u128 (ab 0 + 1840#64)
  have hp4 := ptsTo_2encodeLE64_u128 (ab 0 + 1856#64); have h1120 := ptsToUninit_1120_7x160 (ab 0 + 192#64)
  have hs1 := ptsToUninit_160_10x16 (ab 0 + 192#64); have hs2 := ptsToUninit_160_10x16 (ab 0 + 352#64)
  have hs3 := ptsToUninit_160_10x16 (ab 0 + 512#64)
  have hs4_a : ptsToUninit (ab 0 + 672#64) 160 =
      (ptsToUninit (ab 0 + 672#64) 96 ∗ ptsToUninit (ab 0 + 768#64) 16 ∗ ptsToUninit (ab 0 + 784#64) 16 ∗ ptsToUninit (ab 0 + 800#64) 32) := by
    have a := ptsToUninit_split (ab 0 + 672#64) 96 64; have b := ptsToUninit_split (ab 0 + 768#64) 16 48
    have c := ptsToUninit_split (ab 0 + 784#64) 16 32; simp only [BitVec.add_assoc, BitVec.reduceAdd] at a b c; rw [a, b, c]
  have hs5_a : ptsToUninit (ab 0 + 832#64) 160 =
      (ptsToUninit (ab 0 + 832#64) 64 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗ ptsToUninit (ab 0 + 912#64) 16 ∗ ptsToUninit (ab 0 + 928#64) 64) := by
    have a := ptsToUninit_split (ab 0 + 832#64) 64 96; have b := ptsToUninit_split (ab 0 + 896#64) 16 80
    have c := ptsToUninit_split (ab 0 + 912#64) 16 64; simp only [BitVec.add_assoc, BitVec.reduceAdd] at a b c; rw [a, b, c]
  have hs7_a : ptsToUninit (ab 0 + 1152#64) 160 =
      (ptsToUninit (ab 0 + 1152#64) 16 ∗ ptsToUninit (ab 0 + 1168#64) 64 ∗ ptsToUninit (ab 0 + 1232#64) 16 ∗ ptsToUninit (ab 0 + 1248#64) 64) := by
    have a := ptsToUninit_split (ab 0 + 1152#64) 16 144; have b := ptsToUninit_split (ab 0 + 1168#64) 64 80
    have c := ptsToUninit_split (ab 0 + 1232#64) 16 64; simp only [BitVec.add_assoc, BitVec.reduceAdd] at a b c; rw [a, b, c]
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp0 hp1 hp2 hp3 hp4 h1120 hs1 hs2 hs3
  sep_rw [hp0, hp1, hp2, hp3, hp4, h1120, hs1, hs2, hs3, hs4_a, hs5_a, hs7_a]
  refine wpOps_load_u128 (ab 0 + 1792#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 1; refine wpOps_load_u128 (ab 0 + 1808#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 3; refine wpOps_load_u64 (selfPtr + 72#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 1
  iterate 50 (first | (refine wpOps_load_u128_0 (by sep_frame; with_reducible exact Entails.rfl) ?_) | prog_pure_n 4 | prog_pure_n 3 | prog_pure_n 2 | prog_pure_n 1 | prog_store)
  repeat (first | (refine wpOps_load_u128_0 (by sep_frame; with_reducible exact Entails.rfl) ?_) | prog_pure_n 4 | prog_pure_n 3 | prog_pure_n 2 | prog_pure_n 1 | prog_store)
  prog_steps 2
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 2
    [.int .w64 (ab 0 + 1792#64), .int .w64 (ab 0 + 1632#64), .int .w64 (ab 0 + 1792#64),
     .int .w64 selfPtr, .int .w64 (ab 0 + 1632#64), .int .w64 (ab 0 + 1968#64),
     .v128 (n0.T2d.l2 ++ n0.T2d.l1), .v128 (n0.T2d.l0 ++ n0.Z.l4), .v128 (n0.T2d.l4 ++ n0.T2d.l3)]
  have hf0 := ptsTo_projNiels51_10le128 (ab 0 + 32#64) n0; have hf1 := ptsTo_projNiels51_10le128 (ab 0 + 192#64) n0
  have hf2 := ptsTo_projNiels51_10le128 (ab 0 + 352#64) n0; have hf3 := ptsTo_projNiels51_10le128 (ab 0 + 512#64) n0
  have hs_32 : ∀ (q : BitVec 64), ptsToUninit q 32 = (ptsToUninit q 16 ∗ ptsToUninit (q + 16#64) 16) := fun q => ptsToUninit_split q 16 16
  have hs_64 : ∀ (q : BitVec 64), ptsToUninit q 64 =
      (ptsToUninit q 16 ∗ ptsToUninit (q + 16#64) 16 ∗ ptsToUninit (q + 32#64) 16 ∗ ptsToUninit (q + 48#64) 16) := by
    intro q; have a := ptsToUninit_split q 16 48; have b := ptsToUninit_split (q + 16#64) 16 32
    have c := ptsToUninit_split (q + 32#64) 16 16; simp only [BitVec.add_assoc, BitVec.reduceAdd] at a b c; rw [a, b, c]
  have hs_96 : ptsToUninit (ab 0 + 672#64) 96 =
      (ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16 ∗ ptsToUninit (ab 0 + 704#64) 16 ∗
       ptsToUninit (ab 0 + 720#64) 16 ∗ ptsToUninit (ab 0 + 736#64) 16 ∗ ptsToUninit (ab 0 + 752#64) 16) := by
    have a := ptsToUninit_split (ab 0 + 672#64) 32 64
    simp only [hs_32, hs_64, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc] at a; exact a
  have hs6 := ptsToUninit_160_10x16 (ab 0 + 992#64)
  have hp_x := hs_32 (ab 0 + 1632#64); have hp_y := hs_32 (ab 0 + 1672#64); have hp_z := hs_32 (ab 0 + 1712#64)
  have hb4 := hs_32 (ab 0 + 800#64); have hb5a := hs_64 (ab 0 + 832#64); have hb5b := hs_64 (ab 0 + 928#64)
  have hb7a := hs_64 (ab 0 + 1168#64); have hb7b := hs_64 (ab 0 + 1248#64)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hf0 hf1 hf2 hf3 hs6 hp_x hp_y hp_z hb4 hb5a hb5b hb7a hb7b
  sep_rw [hf0, hf1, hf2, hf3, hs_96, hb4, hb5a, hb5b, hs6, hb7a, hb7b, hp_x, hp_y, hp_z]
  prog_enter
  iterate 50 (first | (refine wpOps_load_u128_0 (by sep_frame; with_reducible exact Entails.rfl) ?_) | prog_pure_n 4 | prog_pure_n 3 | prog_pure_n 2 | prog_pure_n 1 | prog_store)
  iterate 50 (first | (refine wpOps_load_u128_0 (by sep_frame; with_reducible exact Entails.rfl) ?_) | prog_pure_n 4 | prog_pure_n 3 | prog_pure_n 2 | prog_pure_n 1 | prog_store)
  iterate 24 (first | (refine wpOps_load_u128_0 (by sep_frame; with_reducible exact Entails.rfl) ?_) | prog_pure_n 4 | prog_pure_n 3 | prog_pure_n 2 | prog_pure_n 1 | prog_store)
  prog_steps 1; refine wpOps_load_u128 (selfPtr + 56#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 5; refine wpOps_load_u128 (selfPtr + 40#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 5; refine wpOps_load_u128 (selfPtr + 80#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 1; refine wpOps_load_u128 (selfPtr + 96#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 6; refine wpOps_load_u128 selfPtr rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 1; refine wpOps_load_u128 (selfPtr + 16#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps_block
  let pProj : Proj51Point := ⟨pt.X, pt.Y, pt.Z⟩
  have hp_fold : (ptsTo (ab 0 + 1632#64) .full (Val.encodeLE .w128 (.v128 (pt.X.l1 ++ pt.X.l0))) ∗
      ptsTo (ab 0 + 1648#64) .full (Val.encodeLE .w128 (.v128 (pt.X.l3 ++ pt.X.l2))) ∗
      ptsTo (ab 0 + 1664#64) .full (Val.encodeLE .w64 (.int .w64 pt.X.l4)) ∗
      ptsTo (ab 0 + 1672#64) .full (Val.encodeLE .w128 (.v128 (pt.Y.l1 ++ pt.Y.l0))) ∗
      ptsTo (ab 0 + 1688#64) .full (Val.encodeLE .w128 (.v128 (pt.Y.l3 ++ pt.Y.l2))) ∗
      ptsTo (ab 0 + 1704#64) .full (Val.encodeLE .w64 (.int .w64 pt.Y.l4)) ∗
      ptsTo (ab 0 + 1712#64) .full (Val.encodeLE .w128 (.v128 (pt.Z.l1 ++ pt.Z.l0))) ∗
      ptsTo (ab 0 + 1728#64) .full (Val.encodeLE .w128 (.v128 (pt.Z.l3 ++ pt.Z.l2))) ∗
      ptsTo (ab 0 + 1744#64) .full (Val.encodeLE .w64 (.int .w64 pt.Z.l4))) =
      ptsTo (ab 0 + 1632#64) .full (proj51Bytes pProj) := by
    rw [ptsTo_proj51_fields (ab 0 + 1632#64) .full pProj,
      fe51Bytes_ptsTo16_eq (ab 0 + 1632#64), fe51Bytes_ptsTo16_eq (ab 0 + 1632#64 + 40#64),
      fe51Bytes_ptsTo16_eq (ab 0 + 1632#64 + 80#64)]
    simp only [pProj, ptsTo_encodeLE128_u128, ptsTo_encodeLE64_u64,
      BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]
    rfl
  have h0_sing : ptsTo (ab 0 + 32#64) .full (projNiels51Bytes n0) =
      ptsTo (ab 0 + 32#64) .full (projNielsTableBytes [n0]) := by
    rw [projNielsTableBytes_singleton]
  sep_rw [hp_fold, h0_sing, ← hself_u]
  refine bupd_elim_wpOps_call
    (Q := ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 outPtr) ∗
      ptsToUninit (ab 0 + 16#64) 16 ∗ ptsTo (ab 0 + 32#64) .full (projNielsTableBytes [n0]) ∗
      ptsToUninit (ab 0 + 192#64) 1120 ∗ ptsToUninit (ab 0 + 1312#64) 160 ∗
      ptsToUninit (ab 0 + 1472#64) 160 ∗ ptsTo (ab 0 + 1632#64) .full (proj51Bytes pProj) ∗
      ptsToUninit (ab 0 + 1752#64) 40 ∗ ptsToUninit (ab 0 + 1792#64) 160 ∗
      ptsToUninit (ab 0 + 1952#64) 16 ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id) .discarded (fe51Bytes fe51EdD2) ∗
      ptsToUninit outPtr 1280 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt)) ?_ ?_
  · refine bupd_step_frame (by sep_frame; exact Entails.rfl) (AtomSep.ptsToU64_to_uninit (ab 0) n0.Y_plus_X.l3) ?_
    refine bupd_step_frame (by sep_frame; exact Entails.rfl) (AtomSep.ptsToU64_to_uninit (ab 0 + 16#64) n0.Y_plus_X.l2) ?_
    refine bupd_step_frame (by sep_frame; exact Entails.rfl) (AtomSep.ptsToU64_to_uninit (ab 0 + 24#64) n0.Y_plus_X.l1) ?_
    refine bupd_step_frame (by sep_frame; exact Entails.rfl) (bupd_uninit (ab 0 + 192#64) (projNiels51Bytes n0) 160 (by simp [projNiels51Bytes, length_fe51Bytes])) ?_
    refine bupd_step_frame (by sep_frame; exact Entails.rfl) (bupd_uninit (ab 0 + 352#64) (projNiels51Bytes n0) 160 (by simp [projNiels51Bytes, length_fe51Bytes])) ?_
    refine bupd_step_frame (by sep_frame; exact Entails.rfl) (bupd_uninit (ab 0 + 512#64) (projNiels51Bytes n0) 160 (by simp [projNiels51Bytes, length_fe51Bytes])) ?_
    refine bupd_step_frame (by sep_frame; exact Entails.rfl) (reclaim_projNiels51_10le128 (ab 0 + 672#64) n0) ?_
    refine bupd_step_frame (by sep_frame; exact Entails.rfl) (reclaim_projNiels51_10le128 (ab 0 + 832#64) n0) ?_
    refine bupd_step_frame (by sep_frame; exact Entails.rfl) (reclaim_projNiels51_10le128 (ab 0 + 992#64) n0) ?_
    refine bupd_step_frame (by sep_frame; exact Entails.rfl) (reclaim_projNiels51_10le128 (ab 0 + 1152#64) n0) ?_
    have hrec0 := reclaim_projNiels51_10u128 (ab 0 + 1792#64) n0
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrec0
    refine bupd_step_frame (by sep_frame; exact Entails.rfl) hrec0 ?_
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    rw [ptsToUninit_split (ab 0 + 16#64) 8 8, ptsToUninit_1120_7x160 (ab 0 + 192#64)]
    conv => rhs; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  · apply wpProgOps_call_projDouble (ed51Valid_to_proj51Valid hpt)
      (ab_slot_bnd64 hab_bnd (off := 1792) (sz := 160) (by decide))
      (ab_slot_bnd64 hab_bnd (off := 1632) (sz := 120) (by decide))
      (hargs := rfl) (hpre := by sep_frame; exact Entails.rfl)
    intro c2 hc2
    have ⟨hcX, hcY, hcZ, hcT⟩ := completed51Valid_wide hc2
    have hc2_f := ptsTo_completed51_fields (ab 0 + 1792#64) .full c2
    have hu2_f := ptsToUninit_160_4x40 (ab 0 + 1312#64)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hc2_f hu2_f
    sep_rw [hc2_f, hu2_f]
    prog_steps_block
    apply wpProgOps_call_fe51Mul hcX hcT
      (ab_slot_bnd64 hab_bnd (off := 1312) (sz := 40) (by decide)) (ab_slot_bnd64 hab_bnd (off := 1792) (sz := 40) (by decide))
      (ab_slot_bnd64 hab_bnd (off := 1912) (sz := 40) (by decide)) (hargs := rfl) (hpre := by sep_frame; exact Entails.rfl)
    intro X2 hXt hX; prog_steps_block
    apply wpProgOps_call_fe51Mul hcY hcZ
      (ab_slot_bnd64 hab_bnd (off := 1352) (sz := 40) (by decide)) (ab_slot_bnd64 hab_bnd (off := 1832) (sz := 40) (by decide))
      (ab_slot_bnd64 hab_bnd (off := 1872) (sz := 40) (by decide)) (hargs := rfl) (hpre := by sep_frame; exact Entails.rfl)
    intro Y2 hYt hY; prog_steps 3
    apply wpProgOps_call_fe51Mul hcZ hcT
      (ab_slot_bnd64 hab_bnd (off := 1392) (sz := 40) (by decide)) (ab_slot_bnd64 hab_bnd (off := 1872) (sz := 40) (by decide))
      (ab_slot_bnd64 hab_bnd (off := 1912) (sz := 40) (by decide)) (hargs := rfl) (hpre := by sep_frame; exact Entails.rfl)
    intro Z2 hZt hZ; prog_steps_block
    apply wpProgOps_call_fe51Mul hcX hcY
      (ab_slot_bnd64 hab_bnd (off := 1432) (sz := 40) (by decide)) (ab_slot_bnd64 hab_bnd (off := 1792) (sz := 40) (by decide))
      (ab_slot_bnd64 hab_bnd (off := 1832) (sz := 40) (by decide)) (hargs := rfl) (hpre := by sep_frame; exact Entails.rfl)
    intro T2 hTt hT; prog_steps 2
    let pt2 : Ed51Point := ⟨X2, Y2, Z2, T2⟩
    have hpt2 : Ed51Valid pt2 (edAdd P P) := completed51_as_ed51_valid hc2 hXt hX hYt hY hZt hZ hTt hT
    have hP : edOnCurve P = true := ed51Valid_onCurve hpt
    refine Entails.trans ?_ (naf_blk4_loop ab outPtr selfPtr dqSelf pt pt2 P hP hpt2
      hout_bnd hd2_bnd hab_bnd Qpost hQ 6 0#64)
    have hpt2_eq := (ptsTo_ed51_fields (ab 0 + 1312#64) .full pt2).symm
    have hc2_eq := (ptsTo_completed51_fields (ab 0 + 1792#64) .full c2).symm
    simp only [pt2, BitVec.add_assoc, BitVec.reduceAdd] at hpt2_eq hc2_eq
    sep_rw [hpt2_eq, hc2_eq]
    refine bupd_step_frame (by sep_frame; exact Entails.rfl) (bupd_uninit (ab 0 + 1632#64) (proj51Bytes pProj) 120 (length_proj51Bytes pProj)) ?_
    refine bupd_step_frame (by sep_frame; exact Entails.rfl) (bupd_uninit (ab 0 + 1792#64) (completed51Bytes c2) 160 (by simp [completed51Bytes, length_fe51Bytes])) ?_
    refine Entails.trans ?_ (AtomSep.bupd_intro _); dsimp only [nafLoopInv]
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ [n0])
    refine AtomSep.pure_sepConj_intro_left ⟨by simp, by simp, by simp, rfl, ?_⟩ ?_
    · intro j hj; have hj0 : j = 0 := (by simp at hj; omega); subst hj0; simpa [edSmul_one_eq hP] using hn0
    · have h496 : ptsToUninit (ab 0 + 1472#64) 496 =
          (ptsToUninit (ab 0 + 1472#64) 160 ∗ ptsToUninit (ab 0 + 1632#64) 120 ∗
           ptsToUninit (ab 0 + 1752#64) 40 ∗ ptsToUninit (ab 0 + 1792#64) 160 ∗ ptsToUninit (ab 0 + 1952#64) 16) := by
        have s1 := ptsToUninit_split (ab 0 + 1472#64) 160 336; have s2 := ptsToUninit_split (ab 0 + 1632#64) 120 216
        have s3 := ptsToUninit_split (ab 0 + 1752#64) 40 176; have s4 := ptsToUninit_split (ab 0 + 1792#64) 160 16
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at s1 s2 s3 s4; rw [s1, s2, s3, s4]
      rw [h496]
      conv => rhs; simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
      sep_perm

private theorem naf_entry_body {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ab : AllocaId → BitVec 64) (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : Ed51Point) (P : EdPoint) (hpt : Ed51Valid pt P)
    (hout_bnd : outPtr.toNat + 1280 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 160 ≤ 2 ^ 64)
    (hd2_bnd : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id).toNat + 40 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 1968 ≤ 2 ^ 64)
    (Qpost : List Val → SepProp)
    (hQ : Qpost [] = |==> ((⌜(ab 0).toNat + 1968 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1968 ∗ emp) ∗
      ⌜([] : List Val) = []⌝ ∗
      (sepExists fun ns : List ProjNiels51 =>
        ⌜ProjNielsNafTable8 ns P⌝ ∗ ptsTo outPtr .full (projNielsTableBytes ns)) ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt))) :
    (ptsToUninit (ab 0) 1968 ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id) .discarded (fe51Bytes fe51EdD2) ∗
      ptsToUninit outPtr 1280 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt)) ⊢
      ProofLib.V4.wpFnTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased nafProg (nafExt pl) {} (fun o _ => onExit o))
        .erased (nafExt pl) {} c25519EdNafLookupFrom_l2 ab Qpost Qpost (fun o _ => onExit o)
        [.int .w64 outPtr, .int .w64 selfPtr] := by
  have hself120_bnd : (selfPtr + 120#64).toNat + 40 ≤ 2 ^ 64 := ab_slot_bnd64 hself_bnd (by decide)
  prog_alloca_split (ab 0) into
    [8, 8, 8, 8, 1280, 160, 160, 32, 8, 32, 8, 32, 8, 40,
     8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 8, 40, 16]
  sep_rw [ptsTo_ed51_init_view selfPtr dqSelf pt]
  prog_enter
  prog_steps_block
  apply wpProgOps_call_fe51Mul (ed51Valid_T_wide hpt) fe51EdD2_tight.toWide
    (ab_slot_bnd64 hab_bnd (off := 1912) (sz := 40) (by decide)) hself120_bnd hd2_bnd
    (hargs := by simp only [ProofLib.V4.envGetList]; rfl)
    (hpre := by sep_frame; exact Entails.rfl)
  intro T2d0 hT2d0_t hT2d0_fp
  let n0 : ProjNiels51 := ⟨fe51Add pt.X pt.Y, fe51Sub pt.Y pt.X, pt.Z, T2d0⟩
  have hn0 : ProjNiels51Valid n0 P := edAsProjNiels_addXY_valid hpt hT2d0_t hT2d0_fp
  sep_rw [ptsTo_encodeLE64_fe51_3u128 (ab 0 + 1904#64) pt.Z.l4 T2d0,
    ptsTo_encodeLE128_u128 (ab 0 + 1888#64), ptsTo_encodeLE128_u128 (ab 0 + 1872#64),
    ptsTo_encodeLE64_u64 (ab 0), ptsTo_encodeLE64_u64 (ab 0 + 16#64),
    ptsTo_encodeLE64_u64 (ab 0 + 24#64), ← ptsTo_ed51_init_view selfPtr dqSelf pt]
  conv => lhs; simp only [BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.add_comm pt.Y.l0 pt.X.l0, BitVec.add_comm pt.Y.l1 pt.X.l1,
    BitVec.add_comm pt.Y.l2 pt.X.l2, BitVec.add_comm pt.Y.l3 pt.X.l3,
    BitVec.add_comm pt.Y.l4 pt.X.l4]
  prog_steps 1; refine wpOps_load_u128 (ab 0 + 1888#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 1; refine wpOps_load_u128 (ab 0 + 1904#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 1; refine wpOps_load_u64 (ab 0 + 16#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 1; refine wpOps_load_u64 (ab 0 + 24#64) rfl (by sep_frame; exact Entails.rfl) ?_
  prog_steps 2
  conv =>
    rhs
    simp only [fe51Sub_l0_eq, fe51Sub_l1_eq, fe51Sub_l2_eq, fe51Sub_l3_eq, fe51Sub_l4_eq,
      BitVec.add_comm pt.Y.l0 pt.X.l0, BitVec.add_comm pt.Y.l1 pt.X.l1,
      BitVec.add_comm pt.Y.l2 pt.X.l2, BitVec.add_comm pt.Y.l3 pt.X.l3,
      BitVec.add_comm pt.Y.l4 pt.X.l4]
  refine Entails.trans ?_ (naf_init_and_double ab outPtr selfPtr dqSelf pt P hpt
    hout_bnd hd2_bnd hab_bnd n0 hn0 Qpost hQ)
  change _ ⊢ _
  conv => lhs; simp only [ProofLib.V4.Tactics.val_encodeLE_w64]
  sep_cancel

/-- Unified-`ctx` `AbiCallOk` contract for `NafLookupTable5<ProjectiveNielsPoint>::from`. -/
theorem naf_lookup5_from_atom_ok_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
      pl)
    (hro_d2 : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl)
    (hmul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hdouble : ∀ (dst src : BitVec 64) (dIn : Dfrac) (p : Proj51Point) (Q : EdPoint),
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hadd_proj : ∀ (dst sPtr oPtr : BitVec 64) (dS dO : Dfrac) (p : Ed51Point) (n : ProjNiels51)
        (Q R : EdPoint),
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctx
        (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hven : ∀ off ∈ nafLookup5FromCallOffsets,
      pl.veneerAt
        rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id
        off = none := by decide) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id)
      ctx
      (nafLookup5FromSpec outPtr selfPtr dqSelf pt P) := by
  have hvenLoaded : ctx ⊢ AtomVeneersLoaded nafAtom pl :=
    Entails.trans (by sep_cancel)
      (atomVeneersLoaded_of_relocs fun r hr hk => hven r.offset (naf_relocs_mem r hr hk))
  have hLinked : ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx nafProg (nafExt pl) nafStackOf .sysv := by
    refine arm64ProgLinked_single (sym := 5) (ccId := 0) (cc := c25519EdNafLookupFrom_cc) ?_ rfl ?_
    · intro s cId c sig sp hCall hCc hSig
      rcases hCall with ⟨rfl, rfl, dst, pA, pB, dA, dB, a, b, rfl⟩ |
        ⟨rfl, rfl, dst, src, dIn, p, Q, rfl⟩ |
        ⟨rfl, rfl, dst, sPtr, oPtr, dS, dO, p, n, Q, R, rfl⟩ |
        ⟨rfl, rfl, dq, srcBs, rfl⟩
      · dsimp [nafExt, c25519EdNafLookupFrom_ccTable] at hCc; injection hCc with hc; subst hc
        refine abiCallOk_seam_fnSpecAt hSig (by dsimp [fe51MulSpec, nafStackOf]; decide) ?_ ?_ (hmul dst pA pB dA dB a b)
        · intro rb; dsimp [fe51MulV4Spec, fe51MulSpec, readCallConvArgs]
          apply AtomSep.pure_sepConj_elim_left; rintro ⟨⟨⟩, ha, hb, h1, h2, h3⟩
          exact AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, rfl, ha, hb, h1, h2, h3⟩ Entails.rfl
        · intro rb rb'; dsimp [fe51MulV4Spec, fe51MulSpec, readCallConvArgs, readCallConvRets]
          exact AtomSep.pure_sepConj_intro_left rfl Entails.rfl
      · dsimp [nafExt, c25519EdNafLookupFrom_ccTable] at hCc; injection hCc with hc; subst hc
        refine abiCallOk_seam_fnSpecAt hSig (by dsimp [projDoubleSpec, nafStackOf]; decide) ?_ ?_ (hdouble dst src dIn p Q)
        · intro rb; dsimp [projDoubleV4Spec, projDoubleSpec, readCallConvArgs]
          apply AtomSep.pure_sepConj_elim_left; rintro ⟨⟨⟩, hp, h1, h2⟩
          exact AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, hp, h1, h2⟩ Entails.rfl
        · intro rb rb'; dsimp [projDoubleV4Spec, projDoubleSpec, readCallConvArgs, readCallConvRets]
          exact AtomSep.pure_sepConj_intro_left rfl Entails.rfl
      · dsimp [nafExt, c25519EdNafLookupFrom_ccTable] at hCc; injection hCc with hc; subst hc
        refine abiCallOk_seam_fnSpecAt hSig (by dsimp [edAddProjNielsSpec, nafStackOf]; decide) ?_ ?_
          (hadd_proj dst sPtr oPtr dS dO p n Q R)
        · intro rb; dsimp [edAddProjNielsV4Spec, edAddProjNielsSpec, readCallConvArgs]
          apply AtomSep.pure_sepConj_elim_left; rintro ⟨⟨⟩, hp, hn, h1, h2, h3⟩
          exact AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, rfl, hp, hn, h1, h2, h3⟩ Entails.rfl
        · intro rb rb'; dsimp [edAddProjNielsV4Spec, edAddProjNielsSpec, readCallConvArgs, readCallConvRets]
          exact AtomSep.pure_sepConj_intro_left rfl Entails.rfl
      · dsimp [nafExt, c25519EdNafLookupFrom_ccTable] at hCc; injection hCc with hc; subst hc
        refine abiCallOk_seam_fnSpecAt hSig (by dsimp [memcpyUninitSpec, nafStackOf]; decide) ?_ ?_ (hmemcpy dq srcBs)
        · intro rb; dsimp [memcpyV4Spec, memcpyUninitSpec, readCallConvArgs, List.map, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs]
          exact Entails.rfl
        · intro rb rb'; dsimp [memcpyV4Spec, memcpyUninitSpec, readCallConvArgs, readCallConvRets, List.map, ProofLib.Arm64.V4.Arm64Loc.readMachineRegs]
          refine Entails.trans (Q := ⌜rb'.x0 = rb.x0⌝ ∗ ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs) (by sep_perm) ?_
          apply AtomSep.pure_sepConj_elim_left; intro hr
          exact AtomSep.pure_sepConj_intro_left (by simp [hr, AtomSep.MachineRegs.readGpr]) Entails.rfl
    · intro envCtx hSym hInd hCc hCalls
      refine (c25519EdNafLookupFrom_lowerSoundWith onExit pl ctx envCtx 576 (fun d => nafStackOf d.sym)
        hcode hvenLoaded (by decide) ?_ ?_).forget
      · intro desc calleeCc sig spec hMem hLookup hSig hCall
        simp only [c25519EdNafLookupFrom_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, by
            have := hCalls _ _ calleeCc sig spec hLookup hSig hCall
            simpa [nafExt, nafSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
              fe51MulSym, projDoubleSym, edAddProjNielsSym, BitVec.add_zero] using this⟩
      · intro desc hMem
        simp only [c25519EdNafLookupFrom_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl
        simp [hSym, nafExt, nafSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom]
  refine AbiCallOk.conseq
    (by dsimp [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, nafLookup5FromSpec, nafStackOf,
      c25519EdNafLookupFrom_hints]; decide)
    ?_ ?_ (abiCallOk_of_wpProgCall_ctx (tp := 0#64) (sym := 5) (ccId := 0) (cc := c25519EdNafLookupFrom_cc)
      (spec := nafLookup5FromV4Spec outPtr selfPtr dqSelf pt P) hLinked rfl
      (sig := AtomSep.ABI.V2.CallSig.sret 1 (nafStackOf 5) .sysv) rfl ?_)
  · intro rb
    dsimp [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, nafLookup5FromV4Spec, nafLookup5FromSpec,
      readCallConvArgs, c25519EdNafLookupFrom_cc]
    apply AtomSep.pure_sepConj_elim_left; rintro ⟨h8, h0, hpt, h1, h2⟩
    exact AtomSep.pure_sepConj_intro_left ⟨by subst h8 h0; rfl, hpt, h1, h2⟩ Entails.rfl
  · intro rb rb'
    dsimp [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, nafLookup5FromV4Spec, nafLookup5FromSpec,
      readCallConvArgs, readCallConvRets, c25519EdNafLookupFrom_cc]
    apply AtomSep.pure_sepConj_elim_left; intro _; exact Entails.rfl
  · intro args
    dsimp only [nafLookup5FromV4Spec]
    refine Entails.trans (sepConj_mono_left _ (Entails.trans hro_d2 (roData_edD2_ent pl))) ?_
    refine Entails.trans (Q := ⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id).toNat + 40 ≤ 2 ^ 64⌝ ∗
      ⌜args = [.int .w64 outPtr, .int .w64 selfPtr] ∧ Ed51Valid pt P ∧
        outPtr.toNat + 1280 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id) .discarded (fe51Bytes fe51EdD2) ∗
      ptsToUninit outPtr 1280 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt)) (by sep_perm) ?_
    apply AtomSep.pure_sepConj_elim_left; intro hd2_bnd
    apply AtomSep.pure_sepConj_elim_left; rintro ⟨rfl, hpt, hout_bnd, hself_bnd⟩
    prog_inline
    intro ab _
    have halloc : ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep c25519EdNafLookupFrom_l2.allocas ab =
        (⌜(ab 0).toNat + 1968 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1968 ∗ emp) := rfl
    refine Entails.trans (Q := ⌜(ab 0).toNat + 1968 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1968 ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id) .discarded (fe51Bytes fe51EdD2) ∗
      ptsToUninit outPtr 1280 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt))
      (by rw [halloc]; sep_perm) ?_
    apply AtomSep.pure_sepConj_elim_left; intro hab_bnd
    exact naf_entry_body ab outPtr selfPtr dqSelf pt P hpt hout_bnd hself_bnd hd2_bnd hab_bnd
      _ (by rw [halloc])

/-- Separated-`ctx` `AbiCallOk` contract for `NafLookupTable5<ProjectiveNielsPoint>::from`. -/
theorem naf_lookup5_from_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul ctxDouble ctxAdd ctxMemcpy : SepProp}
    [SepPersistent ctxMul] [SepPersistent ctxDouble] [SepPersistent ctxAdd] [SepPersistent ctxMemcpy]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hDouble : ∀ (dst src : BitVec 64) (dIn : Dfrac) (p : Proj51Point) (Q : EdPoint),
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctxDouble (projDoubleSpec dst src dIn p Q))
    (hAddProj : ∀ (dst sPtr oPtr : BitVec 64) (dS dO : Dfrac) (p : Ed51Point) (n : ProjNiels51)
        (Q R : EdPoint),
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctxAdd
        (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hMemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctxMemcpy (memcpyUninitSpec dq srcBs))
    (hven : ∀ off ∈ nafLookup5FromCallOffsets,
      pl.veneerAt
        rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id
        off = none := by decide) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id)
      (CodeAtomLoaded
          rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
          pl ∗
        RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl ∗
        ctxMul ∗ ctxDouble ∗ ctxAdd ∗ ctxMemcpy)
      (nafLookup5FromSpec outPtr selfPtr dqSelf pt P) :=
  naf_lookup5_from_atom_ok_ctx outPtr selfPtr dqSelf pt P
    (by sep_cancel) (by sep_cancel)
    (fun _ _ _ _ _ _ _ => AbiCallOk.mono_ctx (by sep_cancel) (hMul _ _ _ _ _ _ _))
    (fun _ _ _ _ _ => AbiCallOk.mono_ctx (by sep_cancel) (hDouble _ _ _ _ _))
    (fun _ _ _ _ _ _ _ _ _ => AbiCallOk.mono_ctx (by sep_cancel) (hAddProj _ _ _ _ _ _ _ _ _))
    (fun _ _ => AbiCallOk.mono_ctx (by sep_cancel) (hMemcpy _ _))
    hven

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromNaf
