/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import GeneratedLean.VDec.C25519V5AffineNielsSelectDecomp
import GeneratedLean.VDec.C25519V5ProjNielsSelectDecomp
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Common.FastSep

/-!
# Verification of `LookupTable::{Affine,Projective}NielsPoint::select` (`EdwardsTablesSelect`)

Proves `affine_lookup_select_atom_ok` and `proj_lookup_select_atom_ok` (`0-sorry`) via ProofLib V5
Tier-0 `MidProg` (`C25519V5AffineNielsSelectDecomp` and `C25519V5ProjNielsSelectDecomp`) for
constant-time signed radix-16 lookup over 8 `AffineNiels51` / `ProjNiels51` table entries in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelect
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToU64 ptsToU128 ptsTo_uninit_of_full
  sepConj_mono sepConj_mono_left sepExists_intro pure_sepConj_intro_left
  sepConj_elim_left sepConj_elim_right
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Common (EdPoint edOnCurve edSmul)
open ProofLib.V4 (AllocaId CallConvId SymId Val V4Fn)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64AbiLowerSoundTermNoTpidrWith arm64V4Arch aapcs64CallConv
)
open ProofLib.Core.V5 (MidProg MidBlockCtx)
open ProofLib.Arm64.V5 (
  Arm64ExtCallee arm64ProgLinked_midFn_ext abiCallOk_of_wpProgCall_gpr
  aapcs64GprVals matchGprList
)
open LibsignalBinary.Generated.Crypto (
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  cst16_off1b0Atom cst16_off1c0Atom cst16_off1d0Atom cst16_off1e0Atom
)
open GeneratedLean.VDec.C25519V5AffineNielsSelectDecomp (
  c25519AffineNielsSelect_ccTable c25519AffineNielsSelect_hints
  c25519AffineNielsSelect_l2 c25519AffineNielsSelect_lowerSoundWith
)
open GeneratedLean.VDec.C25519V5ProjNielsSelectDecomp (
  c25519ProjNielsSelect_ccTable c25519ProjNielsSelect_hints
  c25519ProjNielsSelect_l2 c25519ProjNielsSelect_lowerSoundWith
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51Zero fe51One fe51Sub fe51WeakReduce
  subtleBlackBoxU8Sym subtleBlackBoxU8Spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok umaddl_ushr51_19)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  AffineNiels51 affineNiels51Bytes AffineNiels51Valid length_affineNiels51Bytes
  ProjNiels51 projNiels51Bytes ProjNiels51Valid length_projNiels51Bytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  edSignedSmul affineNielsTableBytes fe51AffineNielsZero AffineNielsTable8 affineLookupSelectSpec
  projNielsTableBytes fe51ProjNielsZero ProjNielsTable8 projLookupSelectSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath (
  affineNielsNeg projNielsNeg selectStep
  selectAffine8_valid selectProj8_valid
  selectOutAffine selectOutAffine_valid selectOutProj selectOutProj_valid
  w22OfByte w23OfByte w24OfByte
  cst16_off1b0_eq cst16_off1c0_eq cst16_off1d0_eq cst16_off1e0_eq
  bv128_lo64 bv128_zext64 bv128_and_pair bv128_xor_pair
  bv64_xor_cancel_left bv64_xor_cancel_right
  zipSimdLanes_sub_2d zipSimdLanes_usra51_2d dup_2d_const
  ptsTo_affineNiels51Bytes_3 ptsTo_affineNiels51Bytes_select ptsToUninit_120_select
  ptsTo_projNiels51Bytes_4 ptsTo_projNiels51Bytes_select ptsToUninit_160_select
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (fe51Bytes_ptsToU128_eq)

@[expose] def affineSelectCallOffsets : List Nat := [0x74, 0x138]
@[expose] def projSelectCallOffsets : List Nat := [0x80, 0x16c]

/-! ## 1. Shared Rodata, Bitfield, AdvSIMD, Memory, & Loop Helpers -/

private abbrev affSelAtom :=
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom
private abbrev projSelAtom :=
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom

private theorem roData_cst16_ent (atom : ObjDataAtom) (pl : LinkPlacement)
    (v : BitVec 128) (hbytes : atom.bytes = Arm64.leBytes128 v)
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide +kernel) :
    RODataAtomLoaded atom pl ⊢ ptsToU128 (pl.atomAddr atom.id) .discarded v := by
  have h1 := AtomSep.ObjLink.roDataAtomLoaded_noRelocs (atom := atom) (pl := pl) (hnorel := hrel) (hlen := hlen)
  rwa [hbytes] at h1

private theorem x_shl24 (x : BitVec 64) (d : BitVec 8) (hx : x.truncate 8 = d) :
    x.truncate 32 <<< 24 = d.zeroExtend 32 <<< 24 := by
  rw [← hx]; bv_solve

private theorem sxtb32_eq_w22 (x : BitVec 64) (d : BitVec 8) (hx : x.truncate 8 = d) :
    (((x.truncate 32 <<< 24).sshiftRight 24).zeroExtend 64) = w22OfByte d := by
  rw [x_shl24 x d hx]; clear hx x; revert d; decide +kernel

private theorem sbfx7_eq_w23 (x : BitVec 64) (d : BitVec 8) (hx : x.truncate 8 = d) :
    (((x.truncate 32 <<< 24).sshiftRight 31).zeroExtend 64) = w23OfByte d := by
  rw [x_shl24 x d hx]; clear hx x; revert d; decide +kernel

private theorem w24_v5_eq (x : BitVec 64) (d : BitVec 8) (hx : x.truncate 8 = d) :
    (((x.truncate 32 <<< 24).sshiftRight 31 + (x.truncate 32 <<< 24).sshiftRight 24).zeroExtend 64) =
      w24OfByte d := by
  rw [x_shl24 x d hx]; clear hx x; revert d; decide +kernel

private theorem sign_lsr_eq (d : BitVec 8) :
    (((((w22OfByte d).truncate 32 >>> 7) &&& 1#32).zeroExtend 64).truncate 8).zeroExtend 64 =
      if d.toInt < 0 then 1#64 else 0#64 := by
  revert d; decide +kernel

private theorem bv64_k_add_one (k : Fin 9) :
    BitVec.ofNat 64 k.val + 1#64 = BitVec.ofNat 64 (k.val + 1) := by
  apply BitVec.eq_of_toNat_eq; have := k.isLt; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem loop_exit_eq (k : Fin 9) (hk : 1 ≤ k.val) :
    (BitVec.ofNat 64 (k.val + 1) == 9#64) = decide (¬ k.val < 8) := by
  revert k hk; decide +kernel

private theorem loop_sel_eq (d : BitVec 8) (k : Fin 9) (hk : 1 ≤ k.val) :
    ((if (((w24OfByte d).truncate 32 ^^^ (BitVec.ofNat 64 k.val).truncate 32) &&& 65535#32 !=
          ((w23OfByte d).truncate 16).zeroExtend 32) = true
        then 0#32 else 1#32).zeroExtend 64 |>.truncate 8 |>.zeroExtend 64) =
      if (d.toInt.natAbs == k.val) then 1#64 else 0#64 := by
  revert d k hk; decide +kernel

private theorem dup_2d_const_v5 (x : BitVec 64) :
    (AsmCore.mapSimdLanes true 64 0#128 fun _ => BitVec.zeroExtend 128 x &&& (1#128 <<< 64 - 1#128)) = x ++ x :=
  dup_2d_const x

private theorem ite_and_ff (b : Bool) :
    ((if b then 1#64 else 0#64) &&& 255#64 : BitVec 64) = if b then 1#64 else 0#64 := by
  cases b <;> rfl

private theorem bit_cond (b : Bool) (vn vd : BitVec 128) :
    vd ^^^ ((vd ^^^ vn) &&& ((0#64 - if b then 1#64 else 0#64) ++ (0#64 - if b then 1#64 else 0#64))) =
      if b then vn else vd := by
  cases b <;> bv_solve

private theorem mask_sel64_lr (b : Bool) (a n : BitVec 64) :
    (n &&& (0#64 - if b then 1#64 else 0#64)) ||| (a &&& ((if b then 1#64 else 0#64) - 1#64)) =
      if b then n else a := by
  cases b <;> bv_solve

private theorem bsl_zero (vn vm : BitVec 128) : (((vn ^^^ vm) &&& 0#128) ^^^ vm) = vm := by bv_solve
private theorem bsl_ones (vn vm : BitVec 128) :
    (((vn ^^^ vm) &&& (BitVec.allOnes 64 ++ BitVec.allOnes 64)) ^^^ vm) = vn := by bv_solve
private theorem bif_zero (vn vd : BitVec 128) : (vd ^^^ ((vd ^^^ vn) &&& ~~~0#128)) = vn := by bv_solve
private theorem bif_ones (vn vd : BitVec 128) :
    (vd ^^^ ((vd ^^^ vn) &&& ~~~(BitVec.allOnes 64 ++ BitVec.allOnes 64))) = vd := by bv_solve

private theorem sub_bias0_m51 (x : BitVec 64) : (2251799813684944#64 - x) &&& mask51 = (bias16_0 - x) &&& mask51 := by
  dsimp only [mask51, bias16_0]; bv_solve

private theorem ptsTo_pair128_eq (ptr : BitVec 64) (dq : Dfrac) (q0 q1 : BitVec 128) :
    ptsTo ptr dq (Arm64.leBytes128 q0 ++ Arm64.leBytes128 q1) =
      (ptsToU128 ptr dq q0 ∗ ptsToU128 (ptr + 16#64) dq q1) := by
  dsimp only [ptsToU128]; rw [AtomSep.ptsTo_append (by simp), AtomSep.length_leBytes128]

private theorem ptsTo_pair64_eq (ptr : BitVec 64) (dq : Dfrac) (w0 w1 : BitVec 64) :
    ptsTo ptr dq (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) =
      (ptsToU64 ptr dq w0 ∗ ptsToU64 (ptr + 8#64) dq w1) := by
  dsimp only [ptsToU64]; rw [AtomSep.ptsTo_append (by simp), AtomSep.length_leBytes64]

private theorem fe51_split_0_pair (p : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo p dq (fe51Bytes fe) =
      (ptsToU64 p dq fe.l0 ∗
       ptsToU128 (p + 8#64) dq (fe.l2 ++ fe.l1) ∗
       ptsToU128 (p + 24#64) dq (fe.l4 ++ fe.l3)) := by
  have h : fe51Bytes fe = Arm64.leBytes64 fe.l0 ++
      (Arm64.leBytes128 (fe.l2 ++ fe.l1) ++ Arm64.leBytes128 (fe.l4 ++ fe.l3)) := by
    simp [fe51Bytes, List.append_assoc]
  rw [h, AtomSep.ptsTo_append (by simp [Arm64.leBytes128, Arm64.leBytes64]), AtomSep.length_leBytes64,
    ptsTo_pair128_eq, BitVec.add_assoc]; rfl

private theorem ptsToUninit_split_32 (p : BitVec 64) :
    ptsToUninit p 32 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16) :=
  AtomSep.ptsToUninit_add (addr := p) (m := 16) (n := 16) (by decide)

private theorem ptsToUninit_split_16 (p : BitVec 64) :
    ptsToUninit p 16 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8) :=
  AtomSep.ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide)

private theorem umov_d1_v5 (hi lo : BitVec 64) :
    BitVec.truncate 64 (AsmCore.getSimdLane (hi ++ lo) 64 1) = hi := by
  simp only [AsmCore.getSimdLane, show 1 * 64 = 64 from rfl, show 1#128 <<< 64 - 1#128 = 0xffffffffffffffff#128 from rfl]
  bv_solve

private theorem ext8_v5 (a1 a0 b1 b0 : BitVec 64) :
    ProofLib.Arm64.V4.evalSimdExtVal true (8#4) (a1 ++ a0) (b1 ++ b0) = b0 ++ a1 := by
  simp only [ProofLib.Arm64.V4.evalSimdExtVal, ↓reduceIte, show (8#4 : BitVec 4).toNat * 8 = 64 from rfl]
  bv_bits

private theorem arm64RawSimdEval_usra51 (b1 b0 a1 a0 : BitVec 64) :
    ProofLib.Arm64.V4.arm64RawSimdEval 31138 [.v128 (b1 ++ b0), .v128 (a1 ++ a0)] =
      some [.v128 ((b1 + (a1 >>> 51)) ++ (b0 + (a0 >>> 51)))] := by
  have hKey : ProofLib.Arm64.V4.SimdRawKey.ofRawId? 31138 =
      some (.immShift true true 9#4 5#3 2#5) := by decide +kernel
  have hEv : ProofLib.Arm64.V4.evalSimdImmShiftVal true true 9#4 5#3 2#5 (b1 ++ b0) (a1 ++ a0) =
      some ((b1 + (a1 >>> 51)) ++ (b0 + (a0 >>> 51))) := by
    rw [← zipSimdLanes_usra51_2d a1 a0 b1 b0]
    dsimp only [ProofLib.Arm64.V4.evalSimdImmShiftVal, AsmCore.evalSimdImmShiftNonZeroExt, Except.toOption]
    rfl
  simp [ProofLib.Arm64.V4.arm64RawSimdEval, hKey, hEv]; decide +kernel

private theorem wpOps_isaRaw_usra51
    {A : ProofLib.V4.V4Arch SepProp} [ProofLib.Arm64.V5.HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {b1 b0 a1 a0 : BitVec 64}
    (hIns : ProofLib.V4.envGetList env argVars = [.v128 (b1 ++ b0), .v128 (a1 ++ a0)])
    (hCont : P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit rest
      (.v128 ((b1 + (a1 >>> 51)) ++ (b0 + (a0 >>> 51))) :: env) k) :
    P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit (.isaRaw 31138 argVars :: rest) env k :=
  ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1
    (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128])
    (by decide) (by decide) (by decide +kernel) hIns
    (arm64RawSimdEval_usra51 b1 b0 a1 a0) hCont

private theorem sepExists_sepConj_elim {α : Sort _} {Φ : α → SepProp} {P Q : SepProp}
    (h : ∀ x, (Φ x ∗ P) ⊢ Q) : ((AtomSep.sepExists Φ) ∗ P) ⊢ Q :=
  AtomSep.sepImp_elim (AtomSep.sepExists_elim fun x => AtomSep.sepImp_intro (h x))

private theorem bupd_u128_uninit (p : BitVec 64) (v : BitVec 128) :
    ptsToU128 p .full v ⊢ |==> ptsToUninit p 16 :=
  (AtomSep.length_leBytes128 v) ▸ ptsTo_uninit_of_full p (Arm64.leBytes128 v)

private def bbPre : List (BitVec 64) → SepProp := fun _ => emp
private def bbPost : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x], [r] => ⌜r = (x.truncate 8).zeroExtend 64⌝
  | _, _ => emp

private def selectExtraSymAddr (pl : LinkPlacement) (c0 c1 : ObjDataAtom) : SymId → BitVec 64 :=
  fun s => if s = 0 then pl.atomAddr c0.id else if s = 2 then pl.atomAddr c1.id else 0#64

private def bbCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ccTable : ProofLib.V4.CallConvTable Arm64Loc}
    (hBB : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctx subtleBlackBoxU8Spec)
    (hCc : ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide +kernel) :
    Arm64ExtCallee onExit ctx ccTable .sysv :=
  Arm64ExtCallee.ofAbiCallOk 1 1 1 1 (pl.symAddr subtleBlackBoxU8Sym) bbPre bbPost
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hBB hCc

private theorem ctx_to_bb {a b c d : SepProp} [SepPersistent a] [SepPersistent b] [SepPersistent c] :
    (a ∗ (b ∗ c ∗ d)) ⊢ d :=
  Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))

private theorem ctx_to_emp {a : SepProp} [SepPersistent a] : a ⊢ emp := by
  simpa using AtomSep.sepConj_elim_right a emp

private theorem select_midFn_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxBB : SepProp} [SepPersistent ctxBB]
    (ccTable : ProofLib.V4.CallConvTable Arm64Loc) {abPred : (AllocaId → BitVec 64) → Prop}
    (atom : AtomSep.ObjLink.CodeAtom) (c0 c1 : ObjDataAtom) (offs : List Nat)
    (fn : V4Fn) (entryStack : Nat) (spec : AbiSpec)
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hBB : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctxBB subtleBlackBoxU8Spec)
    (hC0 : c0.bytes = Arm64.leBytes128 (0#64 ++ 1#64))
    (hC1 : c1.bytes = Arm64.leBytes128 (bias16_k ++ bias16_0))
    (hrel : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ offs)
    (hven : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hEntryCc : ccTable.lookup 0 = some (aapcs64CallConv 3 0 0 0 false))
    (hBbCc : ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false))
    (hStack : entryStack ≤ spec.stackNeed)
    (hPre : ∀ rb : AtomSep.MachineRegs, spec.pre rb ⊢ preFn (aapcs64GprVals 3 rb))
    (hPost : ∀ rb rb' : AtomSep.MachineRegs,
      postFn (aapcs64GprVals 3 rb) (aapcs64GprVals 0 rb') ⊢ spec.post rb rb')
    (hLower :
      let ctx := CodeAtomLoaded atom pl ∗ (RODataAtomLoaded c0 pl ∗ RODataAtomLoaded c1 pl ∗ ctxBB)
      let cal := bbCallee (ctx := ctx) (ccTable := ccTable) (AbiCallOk.mono_ctx ctx_to_bb hBB) hBbCc
      let sa := Arm64ExtCallee.symAddrOf 10 (pl.atomAddr atom.id) [cal] (selectExtraSymAddr pl c0 c1)
      let st := Arm64ExtCallee.stackOf 10 entryStack [cal]
      ∀ (envCtx : Arm64EnvCtx),
        envCtx.symAddr = sa →
        envCtx.callsInd = (fun _ _ _ => False) →
        envCtx.callConvs = ccTable →
        (∀ (s : SymId) (cId : CallConvId) (c : ProofLib.V4.CallConv Arm64Loc)
            (sig : AtomSep.ABI.V2.CallSig) (sp : ProofLib.V4.V4CallSpec SepProp),
          ccTable.lookup cId = some c →
          ProofLib.Arm64.V4.callConvToCallSig? c (st s) .sysv = some sig →
          envCtx.calls s cId sp →
          ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (sa s) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)) →
        (ctx ⊢ AtomVeneersLoaded atom pl) →
        Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx
          (aapcs64CallConv 3 0 0 0 false) entryStack .sysv abPred fn)
    (hWp : ∀ (a0 a1 a2 : BitVec 64) (c : MidBlockCtx arm64V4Arch .erased),
      c.fn = fn →
      c.ext.calls 1 1 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 1 1 bbPre bbPost) →
      c.prog.fns 1 = none →
      c.ext.symAddr 0 = pl.atomAddr c0.id →
      c.ext.symAddr 2 = pl.atomAddr c1.id →
      c.post [] =
        |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic fn.allocas c.ab ∗
          postFn [a0, a1, a2] []) →
      (preFn [a0, a1, a2] ∗
       ptsToU128 (pl.atomAddr c0.id) .discarded (0#64 ++ 1#64) ∗
       ptsToU128 (pl.atomAddr c1.id) .discarded (bias16_k ++ bias16_0) ∗
       ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic fn.allocas c.ab) ⊢
        c.wpBlk fn.entry [.int .w64 a0, .int .w64 a1, .int .w64 a2])
    (hC0Rel : c0.relocs = [] := by rfl) (hC0Len : c0.bytes.length = c0.size := by decide +kernel)
    (hC1Rel : c1.relocs = [] := by rfl) (hC1Len : c1.bytes.length = c1.size := by decide +kernel) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl ∗ (RODataAtomLoaded c0 pl ∗ RODataAtomLoaded c1 pl ∗ ctxBB)) spec := by
  let ctx := CodeAtomLoaded atom pl ∗ (RODataAtomLoaded c0 pl ∗ RODataAtomLoaded c1 pl ∗ ctxBB)
  let cal := bbCallee (ctx := ctx) (ccTable := ccTable) (AbiCallOk.mono_ctx ctx_to_bb hBB) hBbCc
  have hVen : ctx ⊢ AtomVeneersLoaded atom pl :=
    Entails.trans ctx_to_emp
      (atomVeneersLoaded_of_relocs fun r hr hk => hven r.offset (hrel r hr hk))
  have hLinked := arm64ProgLinked_midFn_ext
    (entrySym := 10) (entryCcId := 0) (entryAddr := pl.atomAddr atom.id) (entryStack := entryStack)
    (callees := [cal]) (extraSymAddr := selectExtraSymAddr pl c0 c1)
    hEntryCc (by dsimp only [List.map, cal, bbCallee, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
    (by dsimp only [List.map, cal, bbCallee, Arm64ExtCallee.ofAbiCallOk]; decide +kernel)
    (fun envCtx hSa hInd hCc hEnv => hLower envCtx hSa hInd hCc hEnv hVen)
  have hRes := abiCallOk_of_wpProgCall_gpr (sym := 10) (ccId := 0) hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by simpa [Arm64ExtCallee.stackOf, cal, bbCallee, Arm64ExtCallee.ofAbiCallOk] using hStack)
    preFn postFn hPre hPost (fun xs hLen => by
      match xs with
      | [a0, a1, a2] =>
        prog_inline; intro ab _
        let c : MidBlockCtx arm64V4Arch .erased := {
          prog := Arm64ExtCallee.progOf 10 0 fn abPred
          ext := Arm64ExtCallee.envCtxOf 10 (pl.atomAddr atom.id) [cal] (selectExtraSymAddr pl c0 c1)
          cfg := { tlsBase := 0#64 }
          onExit := fun o _ => onExit o
          fn := fn
          ab := ab
          post := fun rets =>
            |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic fn.allocas ab ∗
              matchGprList 0 rets (postFn [a0, a1, a2]))
          tailPost := fun rets =>
            |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic fn.allocas ab ∗
              matchGprList 0 rets (postFn [a0, a1, a2]))
        }
        have hExt : c.ext.calls 1 1 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 1 1 bbPre bbPost) := by
          dsimp only [c, Arm64ExtCallee.envCtxOf, cal, bbCallee, Arm64ExtCallee.ofAbiCallOk]
          exact Or.inl ⟨rfl, rfl, rfl⟩
        have hNoProg : c.prog.fns 1 = none := by
          dsimp only [c, Arm64ExtCallee.progOf]
          rw [MidProg.lookup_add_ne _ _ (by decide), MidProg.lookup_empty]
        have hSym0 : c.ext.symAddr 0 = pl.atomAddr c0.id := by
          simp [c, Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf,
            cal, bbCallee, Arm64ExtCallee.ofAbiCallOk, selectExtraSymAddr]
        have hSym2 : c.ext.symAddr 2 = pl.atomAddr c1.id := by
          simp [c, Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf,
            cal, bbCallee, Arm64ExtCallee.ofAbiCallOk, selectExtraSymAddr]
        refine Entails.trans (by dsimp only [ctx]; sep_cancel : _ ⊢
          (RODataAtomLoaded c0 pl ∗ RODataAtomLoaded c1 pl) ∗
          (preFn [a0, a1, a2] ∗ ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic fn.allocas ab)) ?_
        refine Entails.trans (sepConj_mono_left _ (sepConj_mono
          (roData_cst16_ent c0 pl (0#64 ++ 1#64) hC0 hC0Rel hC0Len)
          (roData_cst16_ent c1 pl (bias16_k ++ bias16_0) hC1 hC1Rel hC1Len))) ?_
        refine Entails.trans (by sep_cancel)
          (hWp a0 a1 a2 c rfl hExt hNoProg hSym0 hSym2 rfl)
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hLen) (by omega) (by omega)
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, cal, bbCallee, Arm64ExtCallee.ofAbiCallOk] using hRes

private theorem progArch_symAddr_eq {c : MidBlockCtx arm64V4Arch .erased} {s : SymId} {a : BitVec 64}
    (h : c.ext.symAddr s = a) :
    (ProofLib.Core.V5.progArch arm64V4Arch .erased c.prog c.ext c.cfg c.onExit).symAddr c.ext s = a := h

private theorem bupd_reclaim_slot16 {c : MidBlockCtx arm64V4Arch .erased}
    {fn : V4Fn} {args : List Val} {P Q R : SepProp} (p : BitVec 64) (v : BitVec 128)
    (hAbs : ProofLib.Core.V5.blockAbsorbsBupd fn 2 1 false = true)
    (hNext : Q ⊢ ProofLib.V4.wpBlockTerm
      (ProofLib.Core.V5.progArch arm64V4Arch .erased c.prog c.ext c.cfg c.onExit)
      .erased c.ext c.cfg fn c.ab c.post c.tailPost c.onExit 1 args)
    (hSplit : P ⊢ (ptsToU128 p .full v ∗ R))
    (hPack : (ptsToUninit p 16 ∗ R) ⊢ Q) :
    P ⊢ ProofLib.V4.wpBlockTerm
      (ProofLib.Core.V5.progArch arm64V4Arch .erased c.prog c.ext c.cfg c.onExit)
      .erased c.ext c.cfg fn c.ab c.post c.tailPost c.onExit 1 args :=
  Entails.trans hSplit
    (Entails.trans (sepConj_mono_left _ (bupd_u128_uninit p v))
      (Entails.trans (AtomSep.bupd_frame_r _ _)
        (Entails.trans (AtomSep.bupd_mono (Entails.trans hPack hNext))
          (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs_false (A := arm64V4Arch) hAbs))))

local macro "sel_b2_finish" d:ident "," hr0:ident ","
    "[" m1:Lean.Parser.Tactic.simpLemma,* "]" "," "[" m2:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  have hm51 : (2251799813685247#64 : BitVec 64) = mask51 := rfl
  have hall64 : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  by_cases hneg : ($d).toInt < 0 <;>
    (simp only [hneg, ↓reduceIte] at $hr0:ident; subst $hr0
     simp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128, ProofLib.V4.Val.as64,
       show (1#64 &&& 255#64 : BitVec 64) = 1#64 from rfl,
       show (0#64 &&& 255#64 : BitVec 64) = 0#64 from rfl,
       show (0#64 - 0#64 : BitVec 64) = 0#64 from rfl,
       show (0#64 - 1#64 : BitVec 64) = 0xffffffffffffffff#64 from rfl,
       show (1#64 - 1#64 : BitVec 64) = 0#64 from rfl,
       show (0#64 ++ 0#64 : BitVec 128) = 0#128 from rfl,
       hall64, $m1,*]
     simp only [hneg, ↓reduceIte, ptsTo_pair128_eq, ptsToU128,
       fe51Sub, fe51Zero, fe51WeakReduce, bv128_lo64, hm51, sub_bias0_m51, umaddl_ushr51_19,
       show (36028797018963952#64 : BitVec 64) = bias16_k from rfl,
       bv128_xor_pair, BitVec.and_zero, BitVec.and_allOnes,
       BitVec.or_zero, BitVec.zero_or, BitVec.zero_add, BitVec.zero_xor,
       bv64_xor_cancel_left, bv64_xor_cancel_right, $m2,*]
     sep_cancel)))

private theorem select_loop_rec {α : Type} {c : MidBlockCtx arm64V4Arch .erased}
    {d : BitVec 8} {stride : Nat} {dq : Dfrac} {elemBytes : α → List (BitVec 8)}
    {stateOf : Nat → α → BitVec 64 → List Val}
    {slotsPre slotsExit : α → SepProp} {exitArgs : α → List Val}
    (hsz : ∀ x : α, (elemBytes x).length = stride)
    (hstep : ∀ (k : Fin 9) (_ : 1 ≤ k.val) (acc nk : α) (ep : BitVec 64) (R : SepProp),
      (let acc' := selectStep d k.val acc nk
       if k.val < 8 then
         (slotsPre acc' ∗ ptsTo ep dq (elemBytes nk) ∗ R) ⊢
           c.wpBlk 1 (stateOf (k.val + 1) acc' (ep + BitVec.ofNat 64 stride))
       else
         (slotsExit acc' ∗ ptsTo ep dq (elemBytes nk) ∗ R) ⊢ c.wpBlk 2 (exitArgs acc')) →
      (slotsPre acc ∗ ptsTo ep dq (elemBytes nk) ∗ R) ⊢ c.wpBlk 1 (stateOf k.val acc ep)) :
    ∀ (rem : List α) (k : Nat), 1 ≤ k → k ≤ 8 → k + rem.length = 9 →
      ∀ (acc : α) (ep : BitVec 64) (R : SepProp), rem.length * stride ≤ 2 ^ 64 →
      let res := (rem.foldl (fun (p : Nat × α) x => (p.1 + 1, selectStep d p.1 p.2 x)) (k, acc)).2
      ((slotsExit res ∗ ptsTo ep dq (rem.flatMap elemBytes) ∗ R) ⊢ c.wpBlk 2 (exitArgs res)) →
      (slotsPre acc ∗ ptsTo ep dq (rem.flatMap elemBytes) ∗ R) ⊢ c.wpBlk 1 (stateOf k acc ep) := by
  intro rem
  induction rem with
  | nil => intro k _ hk8 hk9; simp at hk9; omega
  | cons nk rest ih =>
    intro k hk1 hk8 hk9 acc ep R hbnd res hexit
    have hlen_rest : (rest.flatMap elemBytes).length = rest.length * stride := by
      clear ih hstep hexit hk1 hk8 hk9 hbnd res
      induction rest with | nil => simp | cons y ys ihy => simp [List.flatMap_cons, hsz, ihy, Nat.succ_mul]; omega
    have hcons : ptsTo ep dq ((nk :: rest).flatMap elemBytes) =
        (ptsTo ep dq (elemBytes nk) ∗ ptsTo (ep + BitVec.ofNat 64 stride) dq (rest.flatMap elemBytes)) := by
      change ptsTo ep dq (elemBytes nk ++ rest.flatMap elemBytes) = _
      rw [AtomSep.ptsTo_append (by rw [hsz, hlen_rest]; simp [Nat.succ_mul] at hbnd; omega), hsz]
    rw [hcons] at hexit ⊢
    refine Entails.trans (by sep_cancel)
      (hstep ⟨k, by omega⟩ hk1 acc nk ep (ptsTo (ep + BitVec.ofNat 64 stride) dq (rest.flatMap elemBytes) ∗ R) ?_)
    dsimp only
    cases rest with
    | nil =>
      have hkeq : k = 8 := by simp at hk9; omega
      subst hkeq; simp only [Nat.lt_irrefl, ↓reduceIte]
      exact Entails.trans (by sep_cancel) hexit
    | cons nk' rest' =>
      have hklt : k < 8 := by simp at hk9; omega
      simp only [hklt, ↓reduceIte]
      exact Entails.trans (by sep_cancel)
        (ih (k + 1) (by omega) (by omega) (by simp at hk9 ⊢; omega) (selectStep d k acc nk)
          (ep + BitVec.ofNat 64 stride) (ptsTo ep dq (elemBytes nk) ∗ R)
          (by simp [Nat.succ_mul] at hbnd ⊢; omega) (Entails.trans (by sep_cancel) hexit))

/-! ## 2. `LookupTable<AffineNielsPoint>::select` -/

private def affAccSlotsCore (base : BitVec 64) (acc : AffineNiels51) : SepProp :=
  ptsToU128 base .full (acc.xy2d.l3 ++ acc.xy2d.l2) ∗
  ptsToU128 (base + 32#64) .full (acc.y_plus_x.l1 ++ acc.y_plus_x.l0) ∗
  ptsToU128 (base + 48#64) .full (acc.y_minus_x.l1 ++ acc.y_minus_x.l0) ∗
  ptsToU128 (base + 64#64) .full (acc.y_plus_x.l3 ++ acc.y_plus_x.l2) ∗
  ptsToU128 (base + 80#64) .full (acc.y_minus_x.l3 ++ acc.y_minus_x.l2) ∗
  ptsToU128 (base + 96#64) .full (acc.xy2d.l4 ++ acc.xy2d.l3) ∗
  ptsToU128 (base + 112#64) .full (acc.xy2d.l2 ++ acc.xy2d.l1)

private def affAccSlotsPre (base : BitVec 64) (acc : AffineNiels51) : SepProp :=
  affAccSlotsCore base acc ∗ ptsToUninit (base + 16#64) 16

private def affAccSlotsExit (base : BitVec 64) (acc : AffineNiels51) : SepProp :=
  affAccSlotsCore base acc ∗ AtomSep.sepExists fun v : BitVec 128 => ptsToU128 (base + 16#64) .full v

private def affinePre (outPtr tablePtr : BitVec 64) (dqTab : Dfrac)
    (ns : List AffineNiels51) (P : EdPoint) (d : BitVec 8) : List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
      ⌜x0 = outPtr ∧ x1 = tablePtr ∧ x2.truncate 8 = d ∧
        -8 ≤ d.toInt ∧ d.toInt ≤ 8 ∧ edOnCurve P = true ∧
        AffineNielsTable8 ns P ∧
        outPtr.toNat + 120 ≤ 2 ^ 64 ∧ tablePtr.toNat + 960 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 120 ∗
      ptsTo tablePtr dqTab (affineNielsTableBytes ns)
  | _ => ⌜False⌝

private def affinePost (outPtr tablePtr : BitVec 64) (dqTab : Dfrac)
    (ns : List AffineNiels51) (P : EdPoint) (d : BitVec 8) :
    List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun _ _ =>
    (AtomSep.sepExists fun out : AffineNiels51 =>
      ⌜AffineNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗
      ptsTo outPtr .full (affineNiels51Bytes out)) ∗
    ptsTo tablePtr dqTab (affineNielsTableBytes ns)

private theorem aff_b1_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd c25519AffineNielsSelect_l2 2 1 false = true := by
  decide +kernel

private theorem affine_b1_step (c : MidBlockCtx arm64V4Arch .erased)
    (hFn : c.fn = c25519AffineNielsSelect_l2)
    (hExt : c.ext.calls 1 1 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 1 1 bbPre bbPost))
    (hNoProg : c.prog.fns 1 = none)
    (outPtr entryPtr : BitVec 64) (dqTab : Dfrac)
    (d : BitVec 8) (k : Fin 9) (hk : 1 ≤ k.val) (acc nk : AffineNiels51) (R : SepProp)
    (hnext :
      let acc' := selectStep d k.val acc nk
      if k.val < 8 then
        (affAccSlotsPre (c.ab 0) acc' ∗ ptsTo entryPtr dqTab (affineNiels51Bytes nk) ∗ R) ⊢
          c.wpBlk 1
            [.int .w64 outPtr, .int .w64 acc'.y_plus_x.l4, .int .w64 acc'.y_minus_x.l4,
             .int .w64 (w22OfByte d), .int .w64 (w23OfByte d), .int .w64 (w24OfByte d),
             .int .w64 (entryPtr + 120#64 + 88#64), .int .w64 (BitVec.ofNat 64 (k.val + 1)),
             .int .w64 (c.ab 0 + 128#64), .v128 (acc'.xy2d.l1 ++ acc'.xy2d.l0)]
      else
        (affAccSlotsExit (c.ab 0) acc' ∗ ptsTo entryPtr dqTab (affineNiels51Bytes nk) ∗ R) ⊢
          c.wpBlk 2
            [.int .w64 outPtr, .int .w64 acc'.y_plus_x.l4, .int .w64 acc'.y_minus_x.l4,
             .int .w64 (w22OfByte d), .int .w64 (c.ab 0 + 128#64),
             .v128 (acc'.xy2d.l1 ++ acc'.xy2d.l0)]) :
    (affAccSlotsPre (c.ab 0) acc ∗ ptsTo entryPtr dqTab (affineNiels51Bytes nk) ∗ R) ⊢
      c.wpBlk 1
        [.int .w64 outPtr, .int .w64 acc.y_plus_x.l4, .int .w64 acc.y_minus_x.l4,
         .int .w64 (w22OfByte d), .int .w64 (w23OfByte d), .int .w64 (w24OfByte d),
         .int .w64 (entryPtr + 88#64), .int .w64 (BitVec.ofNat 64 k.val),
         .int .w64 (c.ab 0 + 128#64), .v128 (acc.xy2d.l1 ++ acc.xy2d.l0)] := by
  dsimp only [affAccSlotsPre, affAccSlotsExit, affAccSlotsCore, MidBlockCtx.wpBlk] at hnext ⊢
  rw [hFn] at hnext ⊢
  prog_enter
  prog_steps_block
  prog_ext_call! hExt => r0
  refine AtomSep.pure_sepConj_elim_left ?_; intro hr0
  rw [loop_sel_eq d k hk] at hr0; subst hr0
  rw [ptsTo_affineNiels51Bytes_3 entryPtr dqTab nk,
    fe51Bytes_ptsToU128_eq entryPtr dqTab nk.y_plus_x,
    fe51Bytes_ptsToU128_eq (entryPtr + 40#64) dqTab nk.y_minus_x,
    fe51Bytes_ptsToU128_eq (entryPtr + 80#64) dqTab nk.xy2d]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  rw [show entryPtr + 96#64 = (entryPtr + 80#64) + 16#64 by bv_solve,
    show entryPtr + 112#64 = (entryPtr + 80#64) + 32#64 by bv_solve]
  rw [← fe51Bytes_ptsToU128_eq (entryPtr + 80#64) dqTab nk.xy2d,
    fe51_split_0_pair (entryPtr + 80#64) dqTab nk.xy2d]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  rw [show entryPtr + 88#64 = (entryPtr + 80#64) + 8#64 by bv_solve,
    show entryPtr + 104#64 = (entryPtr + 80#64) + 24#64 by bv_solve,
    show entryPtr + 56#64 = (entryPtr + 40#64) + 16#64 by bv_solve,
    show entryPtr + 72#64 = (entryPtr + 40#64) + 32#64 by bv_solve]
  rw [← fe51_split_0_pair (entryPtr + 80#64) dqTab nk.xy2d,
    ← fe51Bytes_ptsToU128_eq (entryPtr + 40#64) dqTab nk.y_minus_x,
    ← fe51Bytes_ptsToU128_eq entryPtr dqTab nk.y_plus_x,
    ← ptsTo_affineNiels51Bytes_3 entryPtr dqTab nk]
  rw [show entryPtr + 120#64 + 88#64 = entryPtr + 208#64 by bv_solve] at hnext
  simp only [ite_and_ff, dup_2d_const_v5, bit_cond, mask_sel64_lr, bv64_k_add_one k, loop_exit_eq k hk,
    ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
  cases hmatch : (d.toInt.natAbs == k.val) <;>
    (simp only [selectStep, hmatch, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
     let acc' := if (d.toInt.natAbs == k.val) = true then nk else acc
     by_cases hk8 : k.val < 8
     · simp only [hk8, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
       exact bupd_reclaim_slot16 (c.ab 0 + 16#64) (acc.xy2d.l1 ++ acc.xy2d.l0) aff_b1_absorbs_bupd hnext
         (R := affAccSlotsCore (c.ab 0) acc' ∗ ptsTo entryPtr dqTab (affineNiels51Bytes nk) ∗ R)
         (by dsimp only [acc', affAccSlotsCore, ptsToU128]; simp only [hmatch, Bool.false_eq_true, ↓reduceIte]; sep_cancel)
         (by dsimp only [acc', affAccSlotsCore]; simp only [hmatch, Bool.false_eq_true, ↓reduceIte]; sep_cancel)
     · simp only [hk8, not_false_eq_true, decide_true, ↓reduceIte] at hnext ⊢
       refine Entails.trans ?_ hnext
       refine Entails.trans (by dsimp only [acc', affAccSlotsCore, ptsToU128]; simp only [hmatch, Bool.false_eq_true, ↓reduceIte]; sep_cancel : _ ⊢
           ptsToU128 (c.ab 0 + 16#64) .full (acc.xy2d.l1 ++ acc.xy2d.l0) ∗
           (affAccSlotsCore (c.ab 0) acc' ∗ ptsTo entryPtr dqTab (affineNiels51Bytes nk) ∗ R))
         (Entails.trans (sepConj_mono_left _
           (sepExists_intro (fun v : BitVec 128 => ptsToU128 (c.ab 0 + 16#64) .full v)
             (acc.xy2d.l1 ++ acc.xy2d.l0))) (by dsimp only [acc', affAccSlotsCore]; simp only [hmatch, Bool.false_eq_true, ↓reduceIte]; sep_cancel)))

private theorem affine_b2_ok (c : MidBlockCtx arm64V4Arch .erased)
    (hFn : c.fn = c25519AffineNielsSelect_l2)
    (hExt : c.ext.calls 1 1 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 1 1 bbPre bbPost))
    (hNoProg : c.prog.fns 1 = none)
    (pl_cst16_off1c0 : BitVec 64)
    (hSym2 : c.ext.symAddr 2 = pl_cst16_off1c0)
    (outPtr : BitVec 64) (d : BitVec 8) (P : EdPoint) (acc : AffineNiels51)
    (hacc_val : AffineNiels51Valid acc (edSmul d.toInt.natAbs P))
    (tabProps : SepProp)
    (hPost : c.post [] =
      |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic c25519AffineNielsSelect_l2.allocas c.ab ∗
        ((AtomSep.sepExists fun out : AffineNiels51 =>
            ⌜AffineNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗
            ptsTo outPtr .full (affineNiels51Bytes out)) ∗ tabProps))) :
    (affAccSlotsExit (c.ab 0) acc ∗
     ptsToU128 pl_cst16_off1c0 .discarded (bias16_k ++ bias16_0) ∗
     ptsToUninit outPtr 120 ∗ ⌜(c.ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ tabProps) ⊢
      c.wpBlk 2
        [.int .w64 outPtr, .int .w64 acc.y_plus_x.l4, .int .w64 acc.y_minus_x.l4,
         .int .w64 (w22OfByte d), .int .w64 (c.ab 0 + 128#64),
         .v128 (acc.xy2d.l1 ++ acc.xy2d.l0)] := by
  dsimp only [affAccSlotsExit, affAccSlotsCore, MidBlockCtx.wpBlk]
  rw [hFn]
  refine Entails.trans (by sep_cancel : _ ⊢
    (AtomSep.sepExists fun v : BitVec 128 => ptsToU128 (c.ab 0 + 16#64) .full v) ∗
    (ptsToU128 (c.ab 0) .full (acc.xy2d.l3 ++ acc.xy2d.l2) ∗
     ptsToU128 (c.ab 0 + 32#64) .full (acc.y_plus_x.l1 ++ acc.y_plus_x.l0) ∗
     ptsToU128 (c.ab 0 + 48#64) .full (acc.y_minus_x.l1 ++ acc.y_minus_x.l0) ∗
     ptsToU128 (c.ab 0 + 64#64) .full (acc.y_plus_x.l3 ++ acc.y_plus_x.l2) ∗
     ptsToU128 (c.ab 0 + 80#64) .full (acc.y_minus_x.l3 ++ acc.y_minus_x.l2) ∗
     ptsToU128 (c.ab 0 + 96#64) .full (acc.xy2d.l4 ++ acc.xy2d.l3) ∗
     ptsToU128 (c.ab 0 + 112#64) .full (acc.xy2d.l2 ++ acc.xy2d.l1) ∗
     ptsToU128 pl_cst16_off1c0 .discarded (bias16_k ++ bias16_0) ∗
     ptsToUninit outPtr 120 ∗ ⌜(c.ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ tabProps)) ?_
  refine sepExists_sepConj_elim fun v16 => ?_
  prog_enter
  prog_steps_block
  prog_ext_call! hExt => r0
  refine AtomSep.pure_sepConj_elim_left ?_; intro hr0
  rw [sign_lsr_eq d] at hr0
  rw [ptsToUninit_120_select outPtr, ptsToUninit_split_32 outPtr, ptsToUninit_split_32 (outPtr + 48#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  rw [progArch_symAddr_eq hSym2]
  simp only [dup_2d_const_v5]
  prog_steps_block
  simp only [↓reduceIte, zipSimdLanes_sub_2d, umov_d1_v5, dup_2d_const_v5, bv128_and_pair, bv128_xor_pair]
  refine wpOps_isaRaw_usra51 rfl ?_
  prog_steps_block
  simp only [bv128_zext64]
  refine wpOps_isaRaw_usra51 rfl ?_
  prog_steps_block
  prog_enter
  prog_steps_block
  rw [hPost]
  prog_reclaim
  refine Entails.trans ?_ (sepConj_mono_left _
    (Entails.trans (pure_sepConj_intro_left (selectOutAffine_valid hacc_val) (Entails.refl _))
      (sepExists_intro (fun out =>
        ⌜AffineNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗
        ptsTo outPtr .full (affineNiels51Bytes out)) (selectOutAffine d acc))))
  sel_b2_finish d, hr0, [bif_ones, bif_zero],
    [selectOutAffine, affineNielsNeg, ptsTo_affineNiels51Bytes_select, ext8_v5]

theorem affine_lookup_select_atom_ok_of_bb (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxBB : SepProp} [SepPersistent ctxBB]
    (outPtr tablePtr : BitVec 64) (dqTab : Dfrac) (ns : List AffineNiels51) (P : EdPoint) (d : BitVec 8)
    (hBB : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctxBB subtleBlackBoxU8Spec)
    (hven : ∀ off ∈ affineSelectCallOffsets,
      pl.veneerAt
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id)
      (CodeAtomLoaded
          rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom
          pl ∗
        (RODataAtomLoaded cst16_off1b0Atom pl ∗ RODataAtomLoaded cst16_off1c0Atom pl ∗ ctxBB))
      (affineLookupSelectSpec outPtr tablePtr dqTab ns P d) := by
  refine select_midFn_ok c25519AffineNielsSelect_ccTable affSelAtom cst16_off1b0Atom cst16_off1c0Atom
    affineSelectCallOffsets c25519AffineNielsSelect_l2 224 (affineLookupSelectSpec outPtr tablePtr dqTab ns P d)
    (affinePre outPtr tablePtr dqTab ns P d) (affinePost outPtr tablePtr dqTab ns P d)
    hBB cst16_off1b0_eq cst16_off1c0_eq
    (by decide +kernel) hven (by decide +kernel) (by decide +kernel) (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx hSa hInd hCc hEnv hVen =>
      c25519AffineNielsSelect_lowerSoundWith onExit pl _ envCtx 16
        (fun d => Arm64ExtCallee.stackOf 10 224
          [bbCallee (ccTable := c25519AffineNielsSelect_ccTable)
            (AbiCallOk.mono_ctx ctx_to_bb hBB) (by decide +kernel)] d.sym)
        (sepConj_elim_left _ _) hVen
        (by intro d hd; simp [c25519AffineNielsSelect_hints] at hd; subst hd
            dsimp [Arm64ExtCallee.stackOf, bbCallee, Arm64ExtCallee.ofAbiCallOk, subtleBlackBoxU8Spec]; omega)
        (Arm64ExtCallee.lowerCallsBridge hEnv fun desc hd => by
          simp [c25519AffineNielsSelect_hints] at hd; subst hd
          refine ⟨rfl, rfl, ?_⟩
          simp [Arm64ExtCallee.symAddrOf, bbCallee, Arm64ExtCallee.ofAbiCallOk, subtleBlackBoxU8Sym])
        (fun desc hd => by
          simp [c25519AffineNielsSelect_hints] at hd
          rcases hd with rfl | rfl <;>
            simp [hSa, Arm64ExtCallee.symAddrOf, bbCallee, Arm64ExtCallee.ofAbiCallOk, selectExtraSymAddr,
              cst16_off1b0Atom, cst16_off1c0Atom]))
    (fun a0 a1 a2 c hFn hExt hNoProg hSym0 hSym2 hPost => by
      dsimp only [affinePre, MidBlockCtx.wpBlk]
      rw [hFn]
      refine Entails.trans (by sep_cancel : _ ⊢
        ⌜a0 = outPtr ∧ a1 = tablePtr ∧ a2.truncate 8 = d ∧
          -8 ≤ d.toInt ∧ d.toInt ≤ 8 ∧ edOnCurve P = true ∧
          AffineNielsTable8 ns P ∧
          outPtr.toNat + 120 ≤ 2 ^ 64 ∧ tablePtr.toNat + 960 ≤ 2 ^ 64⌝ ∗
        (ptsToUninit outPtr 120 ∗ ptsTo tablePtr dqTab (affineNielsTableBytes ns) ∗
         ptsToU128 (pl.atomAddr cst16_off1b0Atom.id) .discarded (0#64 ++ 1#64) ∗
         ptsToU128 (pl.atomAddr cst16_off1c0Atom.id) .discarded (bias16_k ++ bias16_0) ∗
         ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic c25519AffineNielsSelect_l2.allocas c.ab)) ?_
      refine AtomSep.pure_sepConj_elim_left ?_
      rintro ⟨rfl, rfl, hx2, hd_lo, hd_hi, hP, htab, hout_bnd, htab_bnd⟩
      prog_alloca_split (c.ab 0) into [16, 16, 16, 16, 16, 16, 16, 16]
      prog_enter
      prog_steps_block
      rw [progArch_symAddr_eq hSym0]
      prog_steps_block
      rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try (have := htab.1; simp at this)
      simp only [sxtb32_eq_w22 a2 d hx2, sbfx7_eq_w23 a2 d hx2, w24_v5_eq a2 d hx2,
        ProofLib.V4.Val.encodeLE]
      rw [← hFn]
      change _ ⊢ c.wpBlk 1 _
      refine Entails.trans (by
        dsimp only [affAccSlotsPre, affAccSlotsCore, fe51AffineNielsZero, fe51One, fe51Zero,
          affineNielsTableBytes, ptsToU128]
        have h0 : (0#64 ++ 0#64 : BitVec 128) = 0#128 := rfl
        simp only [h0]
        sep_cancel : _ ⊢
        affAccSlotsPre (c.ab 0) fe51AffineNielsZero ∗
        ptsTo a1 dqTab ([n0, n1, n2, n3, n4, n5, n6, n7].flatMap affineNiels51Bytes) ∗
        (ptsToU128 (pl.atomAddr cst16_off1c0Atom.id) .discarded (bias16_k ++ bias16_0) ∗
         ptsToUninit a0 120 ∗ ⌜(c.ab 0).toNat + 128 ≤ 2 ^ 64⌝))
        (select_loop_rec (c := c) (d := d) (stride := 120) (dq := dqTab)
          (elemBytes := affineNiels51Bytes)
          (stateOf := fun k acc ep =>
            [.int .w64 a0, .int .w64 acc.y_plus_x.l4, .int .w64 acc.y_minus_x.l4,
             .int .w64 (w22OfByte d), .int .w64 (w23OfByte d), .int .w64 (w24OfByte d),
             .int .w64 (ep + 88#64), .int .w64 (BitVec.ofNat 64 k),
             .int .w64 (c.ab 0 + 128#64), .v128 (acc.xy2d.l1 ++ acc.xy2d.l0)])
          (slotsPre := affAccSlotsPre (c.ab 0)) (slotsExit := affAccSlotsExit (c.ab 0))
          (exitArgs := fun acc =>
            [.int .w64 a0, .int .w64 acc.y_plus_x.l4, .int .w64 acc.y_minus_x.l4,
             .int .w64 (w22OfByte d), .int .w64 (c.ab 0 + 128#64),
             .v128 (acc.xy2d.l1 ++ acc.xy2d.l0)])
          length_affineNiels51Bytes
          (fun k hk acc nk ep R hnext =>
            affine_b1_step c hFn hExt hNoProg a0 ep dqTab d k hk acc nk R hnext)
          [n0, n1, n2, n3, n4, n5, n6, n7] 1 (by decide) (by decide) rfl fe51AffineNielsZero a1
          (ptsToU128 (pl.atomAddr cst16_off1c0Atom.id) .discarded (bias16_k ++ bias16_0) ∗
           ptsToUninit a0 120 ∗ ⌜(c.ab 0).toNat + 128 ≤ 2 ^ 64⌝)
          (by simp) ?_)
      exact Entails.trans (by dsimp only [affineNielsTableBytes]; sep_cancel)
        (affine_b2_ok c hFn hExt hNoProg (pl.atomAddr cst16_off1c0Atom.id) hSym2
          a0 d P _ (selectAffine8_valid hd_lo hd_hi hP htab)
          (ptsTo a1 dqTab (affineNielsTableBytes [n0, n1, n2, n3, n4, n5, n6, n7])) hPost))

theorem affine_lookup_select_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr tablePtr : BitVec 64) (dqTab : Dfrac) (ns : List AffineNiels51) (P : EdPoint) (d : BitVec 8)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id := by decide)
    (hven : ∀ off ∈ affineSelectCallOffsets, pl.veneerAt
      rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id
      off = none := by decide) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id)
      (CodeAtomLoaded rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom pl ∗
        (RODataAtomLoaded cst16_off1b0Atom pl ∗ RODataAtomLoaded cst16_off1c0Atom pl ∗
          CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl))
      (affineLookupSelectSpec outPtr tablePtr dqTab ns P d) :=
  affine_lookup_select_atom_ok_of_bb onExit pl outPtr tablePtr dqTab ns P d
    (by rw [hsym_bb]; exact subtle_black_box_u8_atom_ok onExit pl) hven

/-! ## 3. `LookupTable<ProjectiveNielsPoint>::select` -/

private def projAccSlotsCore (base : BitVec 64) (acc : ProjNiels51) : SepProp :=
  ptsToU128 base .full (acc.T2d.l3 ++ acc.T2d.l2) ∗
  ptsToU128 (base + 16#64) .full (acc.Y_minus_X.l1 ++ acc.Y_minus_X.l0) ∗
  ptsToU128 (base + 32#64) .full (acc.Y_plus_X.l1 ++ acc.Y_plus_X.l0) ∗
  ptsToU128 (base + 48#64) .full (acc.Y_minus_X.l3 ++ acc.Y_minus_X.l2) ∗
  ptsToU128 (base + 64#64) .full (acc.Y_plus_X.l3 ++ acc.Y_plus_X.l2) ∗
  ptsToU128 (base + 80#64) .full (acc.Z.l1 ++ acc.Z.l0) ∗
  ptsToU128 (base + 96#64) .full (acc.T2d.l4 ++ acc.T2d.l3) ∗
  ptsToU128 (base + 112#64) .full (acc.T2d.l2 ++ acc.T2d.l1) ∗
  ptsToU128 (base + 128#64) .full (acc.Z.l3 ++ acc.Z.l2)

private def projAccSlotsPre (base : BitVec 64) (acc : ProjNiels51) : SepProp :=
  projAccSlotsCore base acc ∗ ptsToUninit (base + 144#64) 16

private def projAccSlotsExit (base : BitVec 64) (acc : ProjNiels51) : SepProp :=
  projAccSlotsCore base acc ∗ ptsToU128 (base + 144#64) .full (acc.T2d.l1 ++ acc.T2d.l0)

private def projPre (outPtr tablePtr : BitVec 64) (dqTab : Dfrac)
    (ns : List ProjNiels51) (P : EdPoint) (d : BitVec 8) : List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
      ⌜x0 = outPtr ∧ x1 = tablePtr ∧ x2.truncate 8 = d ∧
        -8 ≤ d.toInt ∧ d.toInt ≤ 8 ∧ edOnCurve P = true ∧
        ProjNielsTable8 ns P ∧
        outPtr.toNat + 160 ≤ 2 ^ 64 ∧ tablePtr.toNat + 1280 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 160 ∗
      ptsTo tablePtr dqTab (projNielsTableBytes ns)
  | _ => ⌜False⌝

private def projPost (outPtr tablePtr : BitVec 64) (dqTab : Dfrac)
    (ns : List ProjNiels51) (P : EdPoint) (d : BitVec 8) :
    List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun _ _ =>
    (AtomSep.sepExists fun out : ProjNiels51 =>
      ⌜ProjNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗
      ptsTo outPtr .full (projNiels51Bytes out)) ∗
    ptsTo tablePtr dqTab (projNielsTableBytes ns)

private theorem proj_b1_absorbs_bupd :
    ProofLib.Core.V5.blockAbsorbsBupd c25519ProjNielsSelect_l2 2 1 false = true := by
  decide +kernel

private theorem proj_b1_step (c : MidBlockCtx arm64V4Arch .erased)
    (hFn : c.fn = c25519ProjNielsSelect_l2)
    (hExt : c.ext.calls 1 1 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 1 1 bbPre bbPost))
    (hNoProg : c.prog.fns 1 = none)
    (outPtr entryPtr : BitVec 64) (dqTab : Dfrac)
    (d : BitVec 8) (k : Fin 9) (hk : 1 ≤ k.val) (acc nk : ProjNiels51) (R : SepProp)
    (hnext :
      let acc' := selectStep d k.val acc nk
      if k.val < 8 then
        (projAccSlotsPre (c.ab 0) acc' ∗ ptsTo entryPtr dqTab (projNiels51Bytes nk) ∗ R) ⊢
          c.wpBlk 1
            [.int .w64 outPtr, .int .w64 acc'.Z.l4, .int .w64 acc'.Y_plus_X.l4,
             .int .w64 acc'.Y_minus_X.l4, .int .w64 (w22OfByte d), .int .w64 (w23OfByte d),
             .int .w64 (w24OfByte d), .int .w64 (entryPtr + 160#64 + 128#64),
             .int .w64 (BitVec.ofNat 64 (k.val + 1)), .int .w64 (c.ab 0 + 160#64),
             .v128 (acc'.T2d.l1 ++ acc'.T2d.l0)]
      else
        (projAccSlotsExit (c.ab 0) acc' ∗ ptsTo entryPtr dqTab (projNiels51Bytes nk) ∗ R) ⊢
          c.wpBlk 2
            [.int .w64 outPtr, .int .w64 acc'.Z.l4, .int .w64 acc'.Y_plus_X.l4,
             .int .w64 acc'.Y_minus_X.l4, .int .w64 (w22OfByte d), .int .w64 (c.ab 0 + 160#64),
             .v128 (acc'.T2d.l1 ++ acc'.T2d.l0)]) :
    (projAccSlotsPre (c.ab 0) acc ∗ ptsTo entryPtr dqTab (projNiels51Bytes nk) ∗ R) ⊢
      c.wpBlk 1
        [.int .w64 outPtr, .int .w64 acc.Z.l4, .int .w64 acc.Y_plus_X.l4,
         .int .w64 acc.Y_minus_X.l4, .int .w64 (w22OfByte d), .int .w64 (w23OfByte d),
         .int .w64 (w24OfByte d), .int .w64 (entryPtr + 128#64),
         .int .w64 (BitVec.ofNat 64 k.val), .int .w64 (c.ab 0 + 160#64),
         .v128 (acc.T2d.l1 ++ acc.T2d.l0)] := by
  dsimp only [projAccSlotsPre, projAccSlotsExit, projAccSlotsCore, MidBlockCtx.wpBlk] at hnext ⊢
  rw [hFn] at hnext ⊢
  prog_enter
  prog_steps_block
  prog_ext_call! hExt => r0
  refine AtomSep.pure_sepConj_elim_left ?_; intro hr0
  rw [loop_sel_eq d k hk] at hr0; subst hr0
  rw [ptsTo_projNiels51Bytes_4 entryPtr dqTab nk,
    fe51Bytes_ptsToU128_eq entryPtr dqTab nk.Y_plus_X,
    fe51Bytes_ptsToU128_eq (entryPtr + 40#64) dqTab nk.Y_minus_X,
    fe51Bytes_ptsToU128_eq (entryPtr + 80#64) dqTab nk.Z,
    fe51Bytes_ptsToU128_eq (entryPtr + 120#64) dqTab nk.T2d]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  rw [show entryPtr + 136#64 = (entryPtr + 120#64) + 16#64 by bv_solve,
    show entryPtr + 152#64 = (entryPtr + 120#64) + 32#64 by bv_solve]
  rw [← fe51Bytes_ptsToU128_eq (entryPtr + 120#64) dqTab nk.T2d,
    fe51_split_0_pair (entryPtr + 120#64) dqTab nk.T2d]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  rw [show entryPtr + 128#64 = (entryPtr + 120#64) + 8#64 by bv_solve,
    show entryPtr + 144#64 = (entryPtr + 120#64) + 24#64 by bv_solve]
  rw [← fe51_split_0_pair (entryPtr + 120#64) dqTab nk.T2d,
    fe51Bytes_ptsToU128_eq (entryPtr + 120#64) dqTab nk.T2d]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  rw [show entryPtr + 136#64 = (entryPtr + 120#64) + 16#64 by bv_solve,
    show entryPtr + 152#64 = (entryPtr + 120#64) + 32#64 by bv_solve,
    show entryPtr + 96#64 = (entryPtr + 80#64) + 16#64 by bv_solve,
    show entryPtr + 112#64 = (entryPtr + 80#64) + 32#64 by bv_solve,
    show entryPtr + 56#64 = (entryPtr + 40#64) + 16#64 by bv_solve,
    show entryPtr + 72#64 = (entryPtr + 40#64) + 32#64 by bv_solve]
  rw [← fe51Bytes_ptsToU128_eq (entryPtr + 120#64) dqTab nk.T2d,
    ← fe51Bytes_ptsToU128_eq (entryPtr + 80#64) dqTab nk.Z,
    ← fe51Bytes_ptsToU128_eq (entryPtr + 40#64) dqTab nk.Y_minus_X,
    ← fe51Bytes_ptsToU128_eq entryPtr dqTab nk.Y_plus_X,
    ← ptsTo_projNiels51Bytes_4 entryPtr dqTab nk]
  rw [show entryPtr + 160#64 + 128#64 = entryPtr + 288#64 by bv_solve] at hnext
  simp only [ite_and_ff, dup_2d_const_v5, bit_cond, mask_sel64_lr, bv64_k_add_one k, loop_exit_eq k hk,
    ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
  cases hmatch : (d.toInt.natAbs == k.val) <;>
    (simp only [selectStep, hmatch, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
     let acc' := if (d.toInt.natAbs == k.val) = true then nk else acc
     by_cases hk8 : k.val < 8
     · simp only [hk8, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
       exact bupd_reclaim_slot16 (c.ab 0 + 144#64) (acc'.T2d.l1 ++ acc'.T2d.l0) proj_b1_absorbs_bupd hnext
         (R := projAccSlotsCore (c.ab 0) acc' ∗ ptsTo entryPtr dqTab (projNiels51Bytes nk) ∗ R)
         (by dsimp only [acc', projAccSlotsCore, ptsToU128]; simp only [hmatch, Bool.false_eq_true, ↓reduceIte]; sep_cancel)
         (by dsimp only [acc', projAccSlotsCore]; simp only [hmatch, Bool.false_eq_true, ↓reduceIte]; sep_cancel)
     · simp only [hk8, not_false_eq_true, decide_true, ↓reduceIte] at hnext ⊢
       refine Entails.trans ?_ hnext
       dsimp only [ptsToU128]; sep_cancel)

private theorem proj_b2_ok (c : MidBlockCtx arm64V4Arch .erased)
    (hFn : c.fn = c25519ProjNielsSelect_l2)
    (hExt : c.ext.calls 1 1 (ProofLib.Arm64.V4.Bridges.mkV4GprSpec 1 1 1 bbPre bbPost))
    (hNoProg : c.prog.fns 1 = none)
    (pl_cst16_off1e0 : BitVec 64)
    (hSym2 : c.ext.symAddr 2 = pl_cst16_off1e0)
    (outPtr : BitVec 64) (d : BitVec 8) (P : EdPoint) (acc : ProjNiels51)
    (hacc_val : ProjNiels51Valid acc (edSmul d.toInt.natAbs P))
    (tabProps : SepProp)
    (hPost : c.post [] =
      |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic c25519ProjNielsSelect_l2.allocas c.ab ∗
        ((AtomSep.sepExists fun out : ProjNiels51 =>
            ⌜ProjNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗
            ptsTo outPtr .full (projNiels51Bytes out)) ∗ tabProps))) :
    (projAccSlotsExit (c.ab 0) acc ∗
     ptsToU128 pl_cst16_off1e0 .discarded (bias16_k ++ bias16_0) ∗
     ptsToUninit outPtr 160 ∗ ⌜(c.ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ tabProps) ⊢
      c.wpBlk 2
        [.int .w64 outPtr, .int .w64 acc.Z.l4, .int .w64 acc.Y_plus_X.l4,
         .int .w64 acc.Y_minus_X.l4, .int .w64 (w22OfByte d), .int .w64 (c.ab 0 + 160#64),
         .v128 (acc.T2d.l1 ++ acc.T2d.l0)] := by
  dsimp only [projAccSlotsExit, projAccSlotsCore, MidBlockCtx.wpBlk]
  rw [hFn]
  prog_enter
  prog_steps_block
  prog_ext_call! hExt => r0
  refine AtomSep.pure_sepConj_elim_left ?_; intro hr0
  rw [sign_lsr_eq d] at hr0
  rw [ptsToUninit_160_select outPtr,
    ptsToUninit_split_32 outPtr, ptsToUninit_split_32 (outPtr + 48#64),
    ptsToUninit_split_32 (outPtr + 80#64), ptsToUninit_split_16 (outPtr + 112#64),
    ptsToUninit_split_32 (outPtr + 128#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  rw [progArch_symAddr_eq hSym2]
  simp only [dup_2d_const_v5]
  prog_steps_block
  simp only [dup_2d_const_v5, ↓reduceIte, zipSimdLanes_sub_2d, umov_d1_v5,
    bv128_and_pair, bv128_xor_pair, ext8_v5]
  simp only [bv128_zext64, ext8_v5]
  refine wpOps_isaRaw_usra51 rfl ?_
  prog_steps_block
  refine wpOps_isaRaw_usra51 rfl ?_
  prog_steps_block
  prog_enter
  prog_steps_block
  rw [hPost]
  prog_reclaim
  refine Entails.trans ?_ (sepConj_mono_left _
    (Entails.trans (pure_sepConj_intro_left (selectOutProj_valid hacc_val) (Entails.refl _))
      (sepExists_intro (fun out =>
        ⌜ProjNiels51Valid out (edSignedSmul d.toInt P)⌝ ∗
        ptsTo outPtr .full (projNiels51Bytes out)) (selectOutProj d acc))))
  sel_b2_finish d, hr0, [bsl_ones, bsl_zero, BitVec.or_self],
    [selectOutProj, projNielsNeg, ptsTo_projNiels51Bytes_select, ptsTo_pair64_eq, ptsToU64, BitVec.add_assoc]

theorem proj_lookup_select_atom_ok_of_bb (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxBB : SepProp} [SepPersistent ctxBB]
    (outPtr tablePtr : BitVec 64) (dqTab : Dfrac) (ns : List ProjNiels51) (P : EdPoint) (d : BitVec 8)
    (hBB : AbiCallOk onExit (pl.symAddr subtleBlackBoxU8Sym) ctxBB subtleBlackBoxU8Spec)
    (hven : ∀ off ∈ projSelectCallOffsets,
      pl.veneerAt
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id)
      (CodeAtomLoaded
          rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
          pl ∗
        (RODataAtomLoaded cst16_off1d0Atom pl ∗ RODataAtomLoaded cst16_off1e0Atom pl ∗ ctxBB))
      (projLookupSelectSpec outPtr tablePtr dqTab ns P d) := by
  refine select_midFn_ok c25519ProjNielsSelect_ccTable projSelAtom cst16_off1d0Atom cst16_off1e0Atom
    projSelectCallOffsets c25519ProjNielsSelect_l2 272 (projLookupSelectSpec outPtr tablePtr dqTab ns P d)
    (projPre outPtr tablePtr dqTab ns P d) (projPost outPtr tablePtr dqTab ns P d)
    hBB cst16_off1d0_eq cst16_off1e0_eq
    (by decide +kernel) hven (by decide +kernel) (by decide +kernel) (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx hSa hInd hCc hEnv hVen =>
      c25519ProjNielsSelect_lowerSoundWith onExit pl _ envCtx 16
        (fun d => Arm64ExtCallee.stackOf 10 272
          [bbCallee (ccTable := c25519ProjNielsSelect_ccTable)
            (AbiCallOk.mono_ctx ctx_to_bb hBB) (by decide +kernel)] d.sym)
        (sepConj_elim_left _ _) hVen
        (by intro d hd; simp [c25519ProjNielsSelect_hints] at hd; subst hd
            dsimp [Arm64ExtCallee.stackOf, bbCallee, Arm64ExtCallee.ofAbiCallOk, subtleBlackBoxU8Spec]; omega)
        (Arm64ExtCallee.lowerCallsBridge hEnv fun desc hd => by
          simp [c25519ProjNielsSelect_hints] at hd; subst hd
          refine ⟨rfl, rfl, ?_⟩
          simp [Arm64ExtCallee.symAddrOf, bbCallee, Arm64ExtCallee.ofAbiCallOk, subtleBlackBoxU8Sym])
        (fun desc hd => by
          simp [c25519ProjNielsSelect_hints] at hd
          rcases hd with rfl | rfl <;>
            simp [hSa, Arm64ExtCallee.symAddrOf, bbCallee, Arm64ExtCallee.ofAbiCallOk, selectExtraSymAddr,
              cst16_off1d0Atom, cst16_off1e0Atom]))
    (fun a0 a1 a2 c hFn hExt hNoProg hSym0 hSym2 hPost => by
      dsimp only [projPre, MidBlockCtx.wpBlk]
      rw [hFn]
      refine Entails.trans (by sep_cancel : _ ⊢
        ⌜a0 = outPtr ∧ a1 = tablePtr ∧ a2.truncate 8 = d ∧
          -8 ≤ d.toInt ∧ d.toInt ≤ 8 ∧ edOnCurve P = true ∧
          ProjNielsTable8 ns P ∧
          outPtr.toNat + 160 ≤ 2 ^ 64 ∧ tablePtr.toNat + 1280 ≤ 2 ^ 64⌝ ∗
        (ptsToUninit outPtr 160 ∗ ptsTo tablePtr dqTab (projNielsTableBytes ns) ∗
         ptsToU128 (pl.atomAddr cst16_off1d0Atom.id) .discarded (0#64 ++ 1#64) ∗
         ptsToU128 (pl.atomAddr cst16_off1e0Atom.id) .discarded (bias16_k ++ bias16_0) ∗
         ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic c25519ProjNielsSelect_l2.allocas c.ab)) ?_
      refine AtomSep.pure_sepConj_elim_left ?_
      rintro ⟨rfl, rfl, hx2, hd_lo, hd_hi, hP, htab, hout_bnd, htab_bnd⟩
      prog_alloca_split (c.ab 0) into [16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
      prog_enter
      prog_steps_block
      rw [progArch_symAddr_eq hSym0]
      prog_steps_block
      rcases ns with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ | ⟨n6, _ | ⟨n7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try (have := htab.1; simp at this)
      simp only [sxtb32_eq_w22 a2 d hx2, sbfx7_eq_w23 a2 d hx2, w24_v5_eq a2 d hx2,
        ProofLib.V4.Val.encodeLE]
      rw [← hFn]
      change _ ⊢ c.wpBlk 1 _
      refine Entails.trans (by
        dsimp only [projAccSlotsPre, projAccSlotsCore, fe51ProjNielsZero, fe51One, fe51Zero,
          projNielsTableBytes, ptsToU128]
        have h0 : (0#64 ++ 0#64 : BitVec 128) = 0#128 := rfl
        simp only [h0]
        sep_cancel : _ ⊢
        projAccSlotsPre (c.ab 0) fe51ProjNielsZero ∗
        ptsTo a1 dqTab ([n0, n1, n2, n3, n4, n5, n6, n7].flatMap projNiels51Bytes) ∗
        (ptsToU128 (pl.atomAddr cst16_off1e0Atom.id) .discarded (bias16_k ++ bias16_0) ∗
         ptsToUninit a0 160 ∗ ⌜(c.ab 0).toNat + 160 ≤ 2 ^ 64⌝))
        (select_loop_rec (c := c) (d := d) (stride := 160) (dq := dqTab)
          (elemBytes := projNiels51Bytes)
          (stateOf := fun k acc ep =>
            [.int .w64 a0, .int .w64 acc.Z.l4, .int .w64 acc.Y_plus_X.l4,
             .int .w64 acc.Y_minus_X.l4, .int .w64 (w22OfByte d), .int .w64 (w23OfByte d),
             .int .w64 (w24OfByte d), .int .w64 (ep + 128#64),
             .int .w64 (BitVec.ofNat 64 k), .int .w64 (c.ab 0 + 160#64),
             .v128 (acc.T2d.l1 ++ acc.T2d.l0)])
          (slotsPre := projAccSlotsPre (c.ab 0)) (slotsExit := projAccSlotsExit (c.ab 0))
          (exitArgs := fun acc =>
            [.int .w64 a0, .int .w64 acc.Z.l4, .int .w64 acc.Y_plus_X.l4,
             .int .w64 acc.Y_minus_X.l4, .int .w64 (w22OfByte d), .int .w64 (c.ab 0 + 160#64),
             .v128 (acc.T2d.l1 ++ acc.T2d.l0)])
          length_projNiels51Bytes
          (fun k hk acc nk ep R hnext =>
            proj_b1_step c hFn hExt hNoProg a0 ep dqTab d k hk acc nk R hnext)
          [n0, n1, n2, n3, n4, n5, n6, n7] 1 (by decide) (by decide) rfl fe51ProjNielsZero a1
          (ptsToU128 (pl.atomAddr cst16_off1e0Atom.id) .discarded (bias16_k ++ bias16_0) ∗
           ptsToUninit a0 160 ∗ ⌜(c.ab 0).toNat + 160 ≤ 2 ^ 64⌝)
          (by simp) ?_)
      exact Entails.trans (by dsimp only [projNielsTableBytes]; sep_cancel)
        (proj_b2_ok c hFn hExt hNoProg (pl.atomAddr cst16_off1e0Atom.id) hSym2
          a0 d P _ (selectProj8_valid hd_lo hd_hi hP htab)
          (ptsTo a1 dqTab (projNielsTableBytes [n0, n1, n2, n3, n4, n5, n6, n7])) hPost))

theorem proj_lookup_select_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr tablePtr : BitVec 64) (dqTab : Dfrac) (ns : List ProjNiels51) (P : EdPoint) (d : BitVec 8)
    (hsym_bb : pl.symAddr subtleBlackBoxU8Sym =
      pl.atomAddr rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom.id := by decide)
    (hven : ∀ off ∈ projSelectCallOffsets,
      pl.veneerAt
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id
        off = none := by decide) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id)
      (CodeAtomLoaded
          rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
          pl ∗
        (RODataAtomLoaded cst16_off1d0Atom pl ∗ RODataAtomLoaded cst16_off1e0Atom pl ∗
          CodeAtomLoaded rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom pl))
      (projLookupSelectSpec outPtr tablePtr dqTab ns P d) :=
  proj_lookup_select_atom_ok_of_bb onExit pl outPtr tablePtr dqTab ns P d
    (by rw [hsym_bb]; exact subtle_black_box_u8_atom_ok onExit pl) hven

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelect
