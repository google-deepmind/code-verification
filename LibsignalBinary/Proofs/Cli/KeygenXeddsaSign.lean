/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenCryptoDefs -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512
import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
import LibsignalBinary.Specifications.CryptoGames.XEdDSA
import LibsignalBinary.Specifications.SignalPqxdh.Model
import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards
import LibsignalBinary.Proofs.Crypto.Sha2.Sha512RoundDefs
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.Edwards
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarAdd
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarMul
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduce
import LibsignalBinary.Proofs.Crypto.Curve25519.Top
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto
import LibsignalBinary.Proofs.Protocol.CoreVerify1
import LibsignalBinary.Proofs.Protocol.CoreVerify2a
import LibsignalBinary.Proofs.Protocol.CoreVerify2b
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Cli.AutoCliEngine
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.KeygenKeyPairGen
import LibsignalBinary.Proofs.Cli.KeygenScalarFromHash
meta import Lean

/-!
# CLI Keygen XEdDSA Multipart Signing & Crypto Bundle (`KeygenXeddsaSign`)

End-to-end proof of `calculate_signature_for_multipart_message::<Coins>`
(`xeddsaSignMultipartAtom`, `289` instructions) across Hash 1 (`+0x0000 → +0x028c`) and Hash 2
(`+0x028c → ret`), together with `keygen_crypto_holds : KeygenCryptoContracts pl` combining
`KeygenKeyPairGen`, `KeygenScalarFromHash`, and `KeygenXeddsaSign`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Cli.KeygenXeddsaSign

open Arm64 (USER_VA_LIMIT leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CalleeSavedPreserved Dfrac Entails GName MachineRegs Reaches SepProp SepPersistent
  StackBelow emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn sepConj_assoc sepExists
  ptsTo_append ptsToUninit_add ptsTo_va_bound sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right sepExists_intro sepExists_mono pure_sepConj_intro_left pers_dup
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.Common (
  clampScalarBytes edAdd edBasepoint edOrderL edSmul edZero encodeEd leBytesToNat natToLeBytes
)
open VerifiedLibraries.MuslRust (
  MuslAllocVmaDepsIfaceAt memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.Mallocng (MallocngBlock MallocngPlacement)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.SHA512 (sha512CompressState)
open CryptoGames.LibsignalSession (PrivateKey)
open CryptoGames.XEdDSA (
  realXeddsaPrimsBase realXeddsaPrims realXeddsaSign realXeddsaSignVec u8Vec sha512StateOf sha512StateBytesBE
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges (clampScalarBytes_map_ofBitVec_eq_signalPqxdh)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edExtToAffine_edExtZero edOnCurve_edBasepoint edOnCurve_edSmul edZero_edAdd
)
open LibsignalBinary.Proofs.Crypto.Sha2.Sha512RoundDefs (rev64_eq_beU64_leBytes64)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Crypto.Aes.Base (getauxvalHwcapSym)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (hwcapCalleeSpec)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (
  Compress512Ctx Sha512HwStorageInv sha512StateBytes sha512StateAt
  compress512Spec_frameX16 compress512Spec_frameX30 compress512_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  ed51Bytes length_ed51Bytes edwardsCompressSpec_frameX16 edwardsCompressSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  ed25519BasepointTableSym ed25519BasepointTableInnerSym
  edwardsScalarMulBasepointTableSpec_frameX16 edwardsScalarMulBasepointTableSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (clampScalarBytes_props list_len32_expand)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarAdd (scalarAddSpec_frameX16 scalarAddSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarMul (scalarMulSpec_frameX16 scalarMulSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduce (scalarFromBytesModOrderSpec_frameX16 scalarFromBytesModOrderSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (
  Curve25519LoadedCtx curve25519_holds curve25519LoadedCtx_edwards edOrderL_lt_two_pow_255
)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PrivateKeyAt RustBoxSliceOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (chunks128)
open LibsignalBinary.Proofs.Protocol.CoreVerify1 (readSlice_16 readSlice_pair32 leBytes128_pair32)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (
  sha512IV sha512BitLen128BE sha512PadBytes sha512DigestBytes sha512StateBytes_length sha512DigestBytes_length
  sha512Streaming_eq_sha512DigestBytes leBytesToNat_natToLeBytes_mod_edOrderL
  chunks128_zero chunks128_one chunks128_append sha512Stream0_ge64_eq bv_lsr7_eq bv_and_mod128_eq bv_and_align128_eq
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2b (reaches_eq_frame uninit_split_to)
open scoped LibsignalBinary.Proofs.Protocol.CoreVerify2b
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  toBEBytes_8_length leBytes64_rev64_eq_toBEBytes_8 Simd8Eq simd_ch csp_of_keep
  reaches_bupd_frame ptsTo_demote_eq ptsTo_merge_at reaches_materialize_frame
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserPoolCtx)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30 rust_alloc_deserHeap0_sym_ok
)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (clamp_and_f8_u8 clamp_bfxil_u8 leBytes128_pair_of_len32)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDraw coinsDraw_fst_length
  ratchetCoinsFillBytesUninitSpec_frameX16 ratchetCoinsFillBytesUninitSpec_frameX30
  ratchet_coins_fill_bytes_uninit_sym_ok
)
open LibsignalBinary.Proofs.Cli.KeygenCryptoDefs (
  xeddsaSignMultipartSym xeddsaSignMultipartAtom cliSha512IvAtom
  KeygenCryptoPlacement KeygenCryptoPrimaryCtx KeygenCryptoLoadedCtx Sha512HasherAt
  scalarFromHashSha512Spec_frameX16 scalarFromHashSha512Spec_frameX30
  scalarFromSha512State xeddsaSignMultipartSpec KeygenCryptoContracts
)
open LibsignalBinary.Proofs.Cli.KeygenKeyPairGen (keypair_generate_coins_sym_ok)
open LibsignalBinary.Proofs.Cli.KeygenScalarFromHash (scalar_from_hash_sha512_atom_ok scalar_from_hash_sha512_sym_ok)

attribute [local irreducible] edSmul sha512CompressState

private meta def isNatLikeType (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``Nat || h.isConstOf ``Int || h.isConstOf ``Fin || h.isConstOf ``BitVec

private meta partial def isArithProp (ty : Lean.Expr) : Bool :=
  let ty := ty.cleanupAnnotations
  let h := ty.getAppFn
  if h.isConstOf ``Eq || h.isConstOf ``Ne || h.isConstOf ``LE.le ||
     h.isConstOf ``LT.lt || h.isConstOf ``GE.ge || h.isConstOf ``GT.gt then
    let args := ty.getAppArgs
    args.size >= 1 && isNatLikeType args[0]!
  else if h.isConstOf ``Not then
    let args := ty.getAppArgs
    args.size == 1 && isArithProp args[0]!
  else if h.isConstOf ``And || h.isConstOf ``Or then
    let args := ty.getAppArgs
    args.size == 2 && (isArithProp args[0]! || isArithProp args[1]!)
  else false

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv

private meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
  if (← Lean.Meta.withReducibleAndInstances do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  if (← Lean.Meta.withReducible do
      let saved ← Lean.saveState
      try g.refl; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  let isFalseGoal := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations.isConstOf ``False
  let g ← if isFalseGoal then pure g else do
    let some g' ← g.falseOrByContra | return
    pure g'
  g.withContext do
    let type ← g.getType
    let lctx ← Lean.getLCtx
    let tryFacts (facts : List Lean.Expr) : Lean.MetaM Bool := do
      let saved ← Lean.saveState
      try
        let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
        Lean.Elab.Tactic.Omega.omega facts g'.mvarId! {}
        let prf ← Lean.instantiateMVars g'
        g.assign prf
        return true
      catch _ =>
        Lean.restoreState saved
        return false
    let mut negFVar? : Option Lean.FVarId := none
    if !isFalseGoal then
      for decl in lctx do
        if decl.isImplementationDetail then continue
        negFVar? := some decl.fvarId
    let mut cands : Array (Lean.Expr × Lean.FVarIdSet × Bool) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      if some decl.fvarId == negFVar? then continue
      let ty ← Lean.instantiateMVars decl.type
      if !(← Lean.Meta.isProp ty) then continue
      if !isArithProp ty then continue
      let fvs := (Lean.collectFVars {} ty).fvarSet
      let isAnd := ty.cleanupAnnotations.getAppFn.isConstOf ``And
      cands := cands.push (decl.toExpr, fvs, !isAnd)
    if let some negFVar := negFVar? then
      let negExpr := Lean.mkFVar negFVar
      let negTy ← Lean.instantiateMVars (← Lean.Meta.inferType negExpr)
      if (← tryFacts [negExpr]) then return
      let seed0 := (Lean.collectFVars {} negTy).fvarSet
      let mut t1a : Array Lean.Expr := #[negExpr]
      let mut t1b : Array Lean.Expr := #[negExpr]
      let mut fvs1 := seed0
      for (e, fvs, nonAnd) in cands do
        if fvarsOverlap fvs seed0 then
          t1b := t1b.push e
          if nonAnd then t1a := t1a.push e
          fvs1 := fvs.foldl (init := fvs1) fun acc fv => acc.insert fv
      if t1a.size > 1 && (← tryFacts t1a.toList) then return
      if t1b.size > t1a.size && (← tryFacts t1b.toList) then return
      let mut t2 : Array Lean.Expr := #[negExpr]
      for (e, fvs, _) in cands do
        if fvarsOverlap fvs fvs1 then
          t2 := t2.push e
      if t2.size > t1b.size && (← tryFacts t2.toList) then return
      let mut t3 : Array Lean.Expr := #[negExpr]
      for (e, _, _) in cands do
        t3 := t3.push e
      if (← tryFacts t3.toList) then return
    else
      let mut t3 : Array Lean.Expr := #[]
      for (e, _, _) in cands do
        t3 := t3.push e
      if t3.size > 0 && (← tryFacts t3.toList) then return
    let allHyps := (← Lean.getLocalHyps).toList
    let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
    Lean.Elab.Tactic.Omega.omega allHyps g'.mvarId! {}
    let prf ← Lean.instantiateMVars g'
    g.assign prf

local elab "pm_omega" : tactic => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore

private theorem bv_off_bnd {p : BitVec 64} {M len : Nat} {off : BitVec 64}
    (hb : p.toNat + M ≤ 2 ^ 64) (ho : off.toNat + len ≤ M) :
    (p + off).toNat + len ≤ 2 ^ 64 := by
  by_cases hl : len = 0
  · subst hl; have := (p + off).isLt; pm_omega
  · rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by pm_omega : p.toNat + off.toNat < 2 ^ 64)]; pm_omega

private theorem bv_off_bnd_nat {p : BitVec 64} {M off len : Nat}
    (hb : p.toNat + M ≤ 2 ^ 64) (ho : off + len ≤ M) :
    (p + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  by_cases h1 : off < 2 ^ 64
  · exact bv_off_bnd hb (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]; exact ho)
  · have hl : len = 0 := by omega
    subst hl; exact Nat.le_of_lt (BitVec.isLt _)

private theorem bv_sub_add_sub (p a b c : BitVec 64) (h : a - b = c := by decide) :
    (p - a) + b = p - c := by
  rw [← h]; bv_omega

private theorem bv_sub_add_sub_add (p a b c d : BitVec 64) (h : b - a = d - c := by decide) :
    (p - a) + b = (p - c) + d := by
  have : (p - a) + b = p + (b - a) := by bv_omega
  rw [this, h]; bv_omega

private theorem bv_sub_sub_eq (p a b c : BitVec 64) (h : a + b = c := by decide) :
    (p - a) - b = p - c := by
  rw [← h]; bv_omega

private theorem bv_sub_off_eq (p : BitVec 64) {d off : Nat} (hd : d < 2 ^ 64) (ho : off ≤ d) :
    p - BitVec.ofNat 64 (d - off) = (p - BitVec.ofNat 64 d) + BitVec.ofNat 64 off := by
  have heq : BitVec.ofNat 64 d - BitVec.ofNat 64 off = BitVec.ofNat 64 (d - off) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (by omega)]; exact ho),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact (bv_sub_add_sub p (BitVec.ofNat 64 d) (BitVec.ofNat 64 off) (BitVec.ofNat 64 (d - off)) heq).symm

private theorem bv_sub_al16 {x : BitVec 64} {d : Nat} (hx : x.toNat % 16 = 0) (hle : d ≤ x.toNat)
    (hd16 : d % 16 = 0 := by decide) (hd64 : d < 2 ^ 64 := by decide) :
    (x - BitVec.ofNat 64 d).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]; exact hle),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]
  omega

private theorem bv_sp530_ge {x : BitVec 64} (h : (x - 0x530#64).toNat + 64 ≤ 2 ^ 48) :
    0x530 ≤ x.toNat := by
  by_contra hlt
  have hlt' : x.toNat < 0x530 := Nat.lt_of_not_le hlt
  have hsub : (x - 0x530#64).toNat = 2 ^ 64 + x.toNat - 0x530 := by
    rw [BitVec.toNat_sub]; change (2 ^ 64 - 0x530 + x.toNat) % 2 ^ 64 = _; omega
  omega

local macro "pm_bv_omega" : tactic => `(tactic| first
  | (rw [BitVec.add_assoc]; rfl)
  | (rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl)
  | (rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl)
  | (rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1; pm_omega)
  | exact bv_sub_add_sub _ _ _ _
  | exact bv_sub_add_sub_add _ _ _ _ _
  | exact bv_sub_sub_eq _ _ _ _
  | (apply bv_off_bnd; assumption; decide)
  | (apply bv_off_bnd_nat; assumption; pm_omega))

attribute [local simp]
  sha512StateBytes_length
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  compress512Spec_frameX16 compress512Spec_frameX30
  ratchetCoinsFillBytesUninitSpec_frameX16 ratchetCoinsFillBytesUninitSpec_frameX30
  scalarFromBytesModOrderSpec_frameX16 scalarFromBytesModOrderSpec_frameX30
  edwardsScalarMulBasepointTableSpec_frameX16 edwardsScalarMulBasepointTableSpec_frameX30
  edwardsCompressSpec_frameX16 edwardsCompressSpec_frameX30
  scalarFromHashSha512Spec_frameX16 scalarFromHashSha512Spec_frameX30
  scalarMulSpec_frameX16 scalarMulSpec_frameX30
  scalarAddSpec_frameX16 scalarAddSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30

local macro "demote_pts " p:term "," bs:term "," hlen:term : tactic =>
  `(tactic| refine reaches_bupd_frame (ptsTo_demote_eq $p $bs $hlen) (by sep_perm) ?_)
local macro "demote_pts_n " p:term "," bs:term "," n:term "," hlen:term : tactic =>
  `(tactic| refine reaches_bupd_frame (ptsTo_demote_eq $p $bs (n := $n) $hlen) (by sep_perm) ?_)
local macro "merge_u " sp:ident off:num m:num n:num : tactic => do
  let off2 := Lean.Syntax.mkNumLit (toString (off.getNat + m.getNat))
  let tot := Lean.Syntax.mkNumLit (toString (m.getNat + n.getNat))
  `(tactic| refine reaches_eq_frame (uninit_split_to $sp $off $m $off2 $n $tot rfl rfl (by pm_omega)).symm (by sep_perm) ?_)

/-! ## 1. Pure XEdDSA Values, Midpoint State, & Shared Helpers -/

private def xeddsaMidOff : BitVec 64 := 0x028c#64
private def xeddsaPrefixBytes : List (BitVec 8) := 0xfe#8 :: List.replicate 31 0xff#8
private def xeddsaSavedIvBytes : List (BitVec 8) :=
  let iv := sha512StateBytes sha512IV
  (iv.drop 48).take 16 ++ (iv.drop 32).take 16 ++ (iv.drop 16).take 16 ++ iv.take 16
private def xeddsaScalarA (sk : PrivateKey) : List (BitVec 8) :=
  natToLeBytes 32 (leBytesToNat (clampScalarBytes sk.bytes.toList) % edOrderL)
private def xeddsaCapA (sk : PrivateKey) : List (BitVec 8) :=
  encodeEd (edSmul (leBytesToNat (xeddsaScalarA sk)) edBasepoint)
private def xeddsaNonceR (sk : PrivateKey) (msg tape : List (BitVec 8)) : List (BitVec 8) :=
  natToLeBytes 32 (leBytesToNat (sha512DigestBytes (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg ++ (coinsDraw tape 64).1)) % edOrderL)

private structure XeddsaMidRegs (pl : LinkPlacement) (sk : PrivateKey) (msg : List (BitVec 8))
    (outResultPtr msgPtr : BitVec 64) (rb0 rbM : MachineRegs) : Prop where
  sp_eq : rbM.sp = rb0.sp - 0x530#64
  fp_eq : rbM.x29 = rb0.sp - 0x60#64
  x19_eq : rbM.x19 = outResultPtr
  x20_eq : rbM.x20 = BitVec.ofNat 64 msg.length
  x21_eq : rbM.x21 = msgPtr
  x22_eq : rbM.x22 = rb0.sp - 0xe0#64
  x23_eq : rbM.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64
  x24_eq : rbM.x24 = (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64
  d8_eq : rbM.simd.v8.truncate 64 = rb0.simd.v8.truncate 64
  d9_eq : rbM.simd.v9.truncate 64 = rb0.simd.v9.truncate 64
  d10_eq : rbM.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  d11_eq : rbM.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  d12_eq : rbM.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  d13_eq : rbM.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  d14_eq : rbM.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  d15_eq : rbM.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

private def xeddsaSaveArea (sp0 : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsToU64 (sp0 - 0x60#64) .full rb0.x29 ∗ ptsToU64 (sp0 - 0x58#64) .full rb0.x30 ∗
  ptsToU64 (sp0 - 0x50#64) .full rb0.x28 ∗ ptsToU64 (sp0 - 0x48#64) .full rb0.x27 ∗
  ptsToU64 (sp0 - 0x40#64) .full rb0.x26 ∗ ptsToU64 (sp0 - 0x38#64) .full rb0.x25 ∗
  ptsToU64 (sp0 - 0x30#64) .full rb0.x24 ∗ ptsToU64 (sp0 - 0x28#64) .full rb0.x23 ∗
  ptsToU64 (sp0 - 0x20#64) .full rb0.x22 ∗ ptsToU64 (sp0 - 0x18#64) .full rb0.x21 ∗
  ptsToU64 (sp0 - 0x10#64) .full rb0.x20 ∗ ptsToU64 (sp0 - 0x08#64) .full rb0.x19

private def xeddsaMidStack (sp0 : BitVec 64) (sk : PrivateKey) (msg tape : List (BitVec 8)) (rb0 : MachineRegs) : SepProp :=
  let sp := sp0 - 0x530#64
  ptsTo sp .full xeddsaSavedIvBytes ∗ ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
  ptsToUninit (sp + 0x060#64) 0x040 ∗ ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
  ptsToUninit (sp + 0x0c0#64) 0x0a0 ∗ ptsTo (sp + 0x160#64) .full (xeddsaCapA sk) ∗
  ptsToUninit (sp + 0x180#64) 0x0d0 ∗ ptsTo (sp + 0x250#64) .full (xeddsaNonceR sk msg tape) ∗
  ptsToUninit (sp + 0x270#64) 0x260 ∗ xeddsaSaveArea sp0 rb0

private theorem encodeEd_len (P : VerifiedLibraries.Common.EdPoint) : (encodeEd P).length = 32 := by unfold encodeEd; simp [natToLeBytes]
private theorem xeddsaPrefixBytes_length : xeddsaPrefixBytes.length = 32 := by decide
private theorem xeddsaSavedIvBytes_length : xeddsaSavedIvBytes.length = 64 := by decide
private theorem xeddsaCapA_length (sk : PrivateKey) : (xeddsaCapA sk).length = 32 := encodeEd_len _
private theorem xeddsaScalarA_length (sk : PrivateKey) : (xeddsaScalarA sk).length = 32 := by unfold xeddsaScalarA; simp [natToLeBytes]
private theorem xeddsaNonceR_length (sk : PrivateKey) (msg tape : List (BitVec 8)) : (xeddsaNonceR sk msg tape).length = 32 := by unfold xeddsaNonceR; simp [natToLeBytes]
private theorem natToLeBytes_mod_edOrderL_lt (n : Nat) : leBytesToNat (natToLeBytes 32 (n % edOrderL)) < edOrderL := by
  rw [(leBytesToNat_natToLeBytes_mod_edOrderL n).1]; exact Nat.mod_lt _ (by decide)
private theorem leBytesToNat_xeddsaScalarA_lt (sk : PrivateKey) : leBytesToNat (xeddsaScalarA sk) < edOrderL := natToLeBytes_mod_edOrderL_lt _
private theorem leBytesToNat_xeddsaNonceR_lt (sk : PrivateKey) (msg tape : List (BitVec 8)) : leBytesToNat (xeddsaNonceR sk msg tape) < edOrderL := natToLeBytes_mod_edOrderL_lt _
private theorem chunks128_spec_eq {n : Nat} {bs : List (BitVec 8)} (h : bs.length = 128 * n) : CryptoVerification.E2E.chunks128 bs = chunks128 n bs := by
  rw [LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Math.chunks128_eq_map_range, h, show (128 * n) / 128 = n by pm_omega]; rfl

private theorem ctx_code_xeddsa {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) : ctx ⊢ CodeAtomLoaded xeddsaSignMultipartAtom pl :=
  Entails.trans hctx (by unfold KeygenCryptoLoadedCtx KeygenCryptoPrimaryCtx; sep_cancel)
private theorem ctx_ro_sha512IV {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) : ctx ⊢ RODataAtomLoaded cliSha512IvAtom pl :=
  Entails.trans hctx (by unfold KeygenCryptoLoadedCtx KeygenCryptoPrimaryCtx; sep_cancel)
private theorem ctx_compress512 {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) : ctx ⊢ Compress512Ctx pl :=
  Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)
private theorem ctx_coins {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) : ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)
private theorem ctx_curve25519 {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) : ctx ⊢ Curve25519LoadedCtx pl :=
  Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)
private theorem ctx_runtime {pl : LinkPlacement} {ctx : SepProp} (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) : ctx ⊢ RuntimeLoadedCtx pl :=
  Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)
private theorem memcpy_from_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : KeygenCryptoPlacement pl) (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (Entails.trans (ctx_runtime hctx) (by unfold RuntimeLoadedCtx; sep_cancel)) (memcpy_uninit_sym_ok dq srcBs hpl.runtime.sym_memcpy)
private theorem roData_cliSha512IV_ptsTo (pl : LinkPlacement) : RODataAtomLoaded cliSha512IvAtom pl ⊢ ptsTo (pl.atomAddr cliSha512IvAtom.id) .discarded (sha512StateBytes sha512IV) := by
  rw [show sha512StateBytes sha512IV = cliSha512IvAtom.bytes by decide]; exact AtomSep.roDataAtomLoaded_noRelocs (atom := cliSha512IvAtom) (pl := pl) rfl rfl

private theorem ptsTo_split_k (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (k : Nat) (hk : k ≤ bs.length) (hbnd : addr.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs = (ptsTo addr dq (bs.take k) ∗ ptsTo (addr + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  have hlen : (bs.take k).length = k := by simp; pm_omega
  have h1 := ptsTo_append (addr := addr) (dq := dq) (bs1 := bs.take k) (bs2 := bs.drop k) (by simp [hlen]; pm_omega)
  rwa [List.take_append_drop, hlen] at h1
private theorem reaches_intro_ctx_entails {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx A R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hA : ctx ⊢ A) (h : Reaches onExit pc (ctx ∗ A ∗ R) post) : Reaches onExit pc (ctx ∗ R) post :=
  Reaches.mono_pre (Entails.trans (sepConj_mono_left R (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hA))) (Entails.of_eq (sepConj_assoc ctx A R))) h
private theorem reaches_drop_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {A Cur Rest : SepProp} {post : BitVec 64 → SepProp}
    (heq : Cur = (A ∗ Rest)) (h : Reaches onExit pc Rest post) : Reaches onExit pc Cur post :=
  Reaches.mono_pre (heq ▸ sepConj_elim_right A Rest) h
private theorem readSlice_32_lo {bs : List (BitVec 8)} (off : Nat) (h : off + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 32) 0) = (bs.drop off).take 16 := by
  unfold AtomSep.Pure.readSlice; rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp; pm_omega), List.drop_zero, List.take_take]; rfl
private theorem readSlice_32_hi {bs : List (BitVec 8)} (off : Nat) (h : off + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 32) 16) = (bs.drop (off + 16)).take 16 := by
  unfold AtomSep.Pure.readSlice; rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp; pm_omega), List.drop_take, List.drop_drop, List.take_take]; rfl
private theorem readSlice_byte_getD {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    (AtomSep.Pure.readSlice bs i 1).getD 0 0#8 = bs.getD i 0#8 := by
  unfold AtomSep.Pure.readSlice; rw [List.drop_eq_getElem_cons hi]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
private theorem ptsTo_merge_cnt16 (p a b : BitVec 64) : (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b)) = ptsTo p .full (leBytes64 a ++ leBytes64 b) :=
  ptsTo_merge_at p .full _ _ 8 rfl (by simp)
private theorem ptsTo_buf128_eq (p : BitVec 64) {rem bufPad : List (BitVec 8)} (hpad : bufPad.length = 127 - rem.length) (hrem : rem.length < 128) :
    (ptsTo p .full rem ∗ ptsTo (p + BitVec.ofNat 64 rem.length) .full bufPad ∗ ptsTo (p + 0x7f#64) .full [BitVec.ofNat 8 rem.length]) =
      ptsTo p .full (rem ++ bufPad ++ [BitVec.ofNat 8 rem.length]) := by
  rw [← sepConj_assoc, ptsTo_merge_at p .full rem bufPad rem.length rfl (by pm_omega), ptsTo_merge_at p .full (rem ++ bufPad) _ 127 (by simp [hpad]; pm_omega) (by simp)]
private theorem merge_st64_copy (dst : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 64) :
    (ptsTo dst .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 32) 0)) ∗
     ptsTo (dst + 0x10#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 32) 16)) ∗
     ptsTo (dst + 0x20#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 32 32) 0)) ∗
     ptsTo (dst + 0x30#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 32 32) 16))) = ptsTo dst .full bs := by
  rw [readSlice_32_lo 0 (by pm_omega), readSlice_32_hi 0 (by pm_omega), readSlice_32_lo 32 (by pm_omega), readSlice_32_hi 32 (by pm_omega),
      ← sepConj_assoc, ← sepConj_assoc, ptsTo_merge_at dst .full _ _ 16 (by simp [hlen]) (by simp [hlen]),
      ptsTo_merge_at dst .full _ _ 32 (by simp [hlen]) (by simp [hlen]), ptsTo_merge_at dst .full _ _ 48 (by simp [hlen]) (by simp [hlen])]
  have h1 : (bs.drop 0).take 16 ++ (bs.drop 16).take 16 = bs.take 32 := by have h := List.take_append_drop 16 (bs.take 32); rw [List.take_take, List.drop_take] at h; simpa using h
  have h2 : bs.take 32 ++ (bs.drop 32).take 16 = bs.take 48 := by have h := List.take_append_drop 32 (bs.take 48); rw [List.take_take, List.drop_take] at h; exact h
  rw [h1, h2, List.take_of_length_le (by simp [hlen] : (bs.drop 48).length ≤ 16), List.take_append_drop]
private theorem sha512_hasher_pack_380 (sp : BitVec 64) {rem bufPad : List (BitVec 8)} {st : List.Vector (BitVec 64) 8} {blockLen : Nat}
    (hbnd : (sp + 0x380#64).toNat + 208 ≤ 2 ^ 64) (hrem : rem.length < 128) (hpad : bufPad.length = 127 - rem.length) (hbl : blockLen < 2 ^ 64) :
    (ptsTo (sp + 0x380#64) .full (rem ++ bufPad ++ [BitVec.ofNat 8 rem.length]) ∗ ptsTo (sp + 0x400#64) .full (sha512StateBytes st) ∗
     ptsTo (sp + 0x440#64) .full (leBytes128 (0#64 ++ BitVec.ofNat 64 blockLen))) ⊢ |==> Sha512HasherAt (sp + 0x380#64) rem st blockLen := by
  rw [← ptsTo_buf128_eq (sp + 0x380#64) hpad hrem, AtomSep.Pure.leBytes128_append]
  have hcnt : ptsTo (sp + 0x440#64) .full (leBytes64 (BitVec.ofNat 64 blockLen) ++ leBytes64 0#64) =
      (ptsToU64 ((sp + 0x380#64) + 0xc0#64) .full (BitVec.ofNat 64 blockLen) ∗ ptsToU64 ((sp + 0x380#64) + 0xc8#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64))) := by
    rw [Nat.div_eq_of_lt hbl, show sp + 0x440#64 = (sp + 0x380#64) + 0xc0#64 by rw [BitVec.add_assoc]; rfl, show (sp + 0x380#64) + 0xc8#64 = ((sp + 0x380#64) + 0xc0#64) + 8#64 by rw [BitVec.add_assoc (sp + 0x380#64) 0xc0#64 8#64]; rfl]; exact ptsTo_append (by simp)
  rw [hcnt, show sp + 0x400#64 = (sp + 0x380#64) + 0x80#64 by rw [BitVec.add_assoc]; rfl]
  refine Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono (ptsTo_demote_eq _ bufPad hpad) Entails.rfl)) Entails.rfl) ?_
  refine Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_mono Entails.rfl (AtomSep.bupd_frame_r _ _)) Entails.rfl) ?_
  refine Entails.trans (AtomSep.sepConj_mono (AtomSep.bupd_frame_l _ _) Entails.rfl) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
  unfold Sha512HasherAt ptsToU8; exact pure_sepConj_intro_left ⟨hbnd, hrem, by pm_omega⟩ (by sep_perm)
private theorem scalarFromSha512State_stream_eq (fullData : List (BitVec 8)) :
    let bl := fullData.length / 128
    scalarFromSha512State ((chunks128 bl (fullData.take (128 * bl))).foldl sha512CompressState sha512IV) (fullData.drop (128 * bl)) bl =
      natToLeBytes 32 (leBytesToNat (sha512DigestBytes fullData) % edOrderL) := by
  dsimp only; unfold scalarFromSha512State; dsimp only
  rw [show fullData.length / 128 * 128 + (fullData.drop (128 * (fullData.length / 128))).length = fullData.length by simp; pm_omega, sha512Streaming_eq_sha512DigestBytes]
private theorem bv_sub64_ofNat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) : BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; pm_omega)]; simp; pm_omega
private theorem sp530_bnd {sp0 : BitVec 64} (h : 0x530 ≤ sp0.toNat) :
    (sp0 - 0x530#64).toNat + 0x530 ≤ 2 ^ 64 := by
  have hlt := sp0.isLt
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h)]
  change sp0.toNat - 0x530 + 0x530 ≤ 2 ^ 64; pm_omega
private theorem sp530_al16 {sp0 : BitVec 64} (h0 : sp0.toNat % 16 = 0) (h : 0x530 ≤ sp0.toNat) :
    (sp0 - 0x530#64).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h)]
  change (sp0.toNat - 0x530) % 16 = 0; pm_omega
private theorem sp530_off_bnd_bv {sp : BitVec 64} {off : BitVec 64} {len : Nat}
    (hb : sp.toNat + 0x530 ≤ 2 ^ 64) (ho : off.toNat + len ≤ 0x530) :
    (sp + off).toNat + len ≤ 2 ^ 64 := by
  by_cases hl : len = 0
  · subst hl; have := (sp + off).isLt; pm_omega
  · rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by pm_omega : sp.toNat + off.toNat < 2 ^ 64)]
    pm_omega
private theorem xeddsaSaveArea_eq_sp {sp0 : BitVec 64} {rb0 : MachineRegs} :
    let sp := sp0 - 0x530#64
    xeddsaSaveArea sp0 rb0 = (ptsTo (sp + 0x4d0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
     ptsTo (sp + 0x4e0#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗ ptsTo (sp + 0x4f0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
     ptsTo (sp + 0x500#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗ ptsTo (sp + 0x510#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
     ptsTo (sp + 0x520#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) := by
  dsimp only; set sp := sp0 - 0x530#64
  have hpair (off : Nat) (a b : BitVec 64) (hoff : off + 16 ≤ 0x530) :
      (ptsToU64 (sp0 - BitVec.ofNat 64 (0x530 - off)) .full a ∗ ptsToU64 (sp0 - BitVec.ofNat 64 (0x530 - off - 8)) .full b) =
      ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes64 a ++ leBytes64 b) := by
    rw [bv_sub_off_eq sp0 (by decide) (by omega : off ≤ 0x530),
        show sp0 - BitVec.ofNat 64 (0x530 - off - 8) = (sp + BitVec.ofNat 64 off) + 8#64 by
          rw [show 0x530 - off - 8 = 0x530 - (off + 8) by omega,
              bv_sub_off_eq sp0 (by decide) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact ptsTo_merge_cnt16 _ a b
  unfold xeddsaSaveArea
  rw [← hpair 0x4d0 rb0.x29 rb0.x30 (by decide), ← hpair 0x4e0 rb0.x28 rb0.x27 (by decide), ← hpair 0x4f0 rb0.x26 rb0.x25 (by decide),
      ← hpair 0x500 rb0.x24 rb0.x23 (by decide), ← hpair 0x510 rb0.x22 rb0.x21 (by decide), ← hpair 0x520 rb0.x20 rb0.x19 (by decide)]; sep_perm
private theorem xeddsaSaveArea_of_pairs (sp0 : BitVec 64) (rb0 : MachineRegs) :
    (ptsTo (sp0 - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo ((sp0 - 0x60#64) + 0x10#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
     ptsTo ((sp0 - 0x60#64) + 0x20#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗ ptsTo ((sp0 - 0x60#64) + 0x30#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
     ptsTo ((sp0 - 0x60#64) + 0x40#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗ ptsTo ((sp0 - 0x60#64) + 0x50#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) =
      xeddsaSaveArea sp0 rb0 := by
  have heq := (xeddsaSaveArea_eq_sp (sp0 := sp0) (rb0 := rb0)).symm
  have ha : sp0 - 0x530#64 + 0x4d0#64 = sp0 - 0x60#64 ∧ sp0 - 0x530#64 + 0x4e0#64 = (sp0 - 0x60#64) + 0x10#64 ∧
      sp0 - 0x530#64 + 0x4f0#64 = (sp0 - 0x60#64) + 0x20#64 ∧ sp0 - 0x530#64 + 0x500#64 = (sp0 - 0x60#64) + 0x30#64 ∧
      sp0 - 0x530#64 + 0x510#64 = (sp0 - 0x60#64) + 0x40#64 ∧ sp0 - 0x530#64 + 0x520#64 = (sp0 - 0x60#64) + 0x50#64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> pm_bv_omega
  rwa [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2] at heq

/-! ## 2. Hash 1 (`+0x0000 → +0x028c`) -/

private theorem merge_buf128_copy (ptr : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 128) :
    (ptsTo ptr .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 16) 0)) ∗
     ptsTo (ptr + 0x10#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 32) 0) ++ leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 32) 16)) ∗
     ptsTo (ptr + 0x30#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 48 32) 0) ++ leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 48 32) 16)) ∗
     ptsTo (ptr + 0x50#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 80 16) 0)) ∗
     ptsTo (ptr + 0x60#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 96 32) 0) ++ leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 96 32) 16))) = ptsTo ptr .full bs := by
  rw [readSlice_16 0 (by pm_omega), readSlice_pair32 16 (by pm_omega), readSlice_pair32 48 (by pm_omega), readSlice_16 80 (by pm_omega), readSlice_pair32 96 (by pm_omega),
      ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ptsTo_merge_at ptr .full _ _ 16 (by simp [hlen]) (by simp [hlen]),
      ptsTo_merge_at ptr .full _ _ 48 (by simp [hlen]) (by simp [hlen]), ptsTo_merge_at ptr .full _ _ 80 (by simp [hlen]) (by simp [hlen]),
      ptsTo_merge_at ptr .full _ _ 96 (by simp [hlen]) (by simp [hlen])]
  have h1 : (bs.drop 0).take 16 ++ (bs.drop 16).take 32 = bs.take 48 := by have h := List.take_append_drop 16 (bs.take 48); rw [List.take_take, List.drop_take] at h; simpa using h
  have h2 : bs.take 48 ++ (bs.drop 48).take 32 = bs.take 80 := by have h := List.take_append_drop 48 (bs.take 80); rw [List.take_take, List.drop_take] at h; exact h
  have h3 : bs.take 80 ++ (bs.drop 80).take 16 = bs.take 96 := by have h := List.take_append_drop 80 (bs.take 96); rw [List.take_take, List.drop_take] at h; exact h
  rw [h1, h2, h3, List.take_of_length_le (by simp [hlen] : (bs.drop 96).length ≤ 32), List.take_append_drop]

private theorem sha512_append64_overflow_eq {preZ rand64 : List (BitVec 8)} (hrand : rand64.length = 64) (hpos : 64 ≤ preZ.length % 128) :
    let n0 := preZ.length / 128; let pos := preZ.length % 128; let rem0 := preZ.drop (128 * n0)
    let st0 := (chunks128 n0 (preZ.take (128 * n0))).foldl sha512CompressState sha512IV; let full := preZ ++ rand64
    full.length / 128 = n0 + 1 ∧ full.drop (128 * (n0 + 1)) = rand64.drop (128 - pos) ∧
      (chunks128 (n0 + 1) (full.take (128 * (n0 + 1)))).foldl sha512CompressState sha512IV = sha512CompressState st0 (rem0 ++ rand64.take (128 - pos)) := by
  dsimp only; set n0 := preZ.length / 128; set pos := preZ.length % 128; set rem0 := preZ.drop (128 * n0); set full := preZ ++ rand64
  have hpos_lt : pos < 128 := Nat.mod_lt _ (by decide)
  have hlen_full : full.length = 128 * (n0 + 1) + (pos - 64) := by simp [full, hrand]; pm_omega
  have hpref_len : (preZ.take (128 * n0)).length = 128 * n0 := by simp; pm_omega
  have hblk_len : (rem0 ++ rand64.take (128 - pos)).length = 128 := by simp [rem0, hrand]; pm_omega
  have hfull_eq : full = (preZ.take (128 * n0) ++ (rem0 ++ rand64.take (128 - pos))) ++ rand64.drop (128 - pos) := by
    dsimp only [full, rem0]; rw [List.append_assoc, List.append_assoc, List.take_append_drop, ← List.append_assoc (preZ.take (128 * n0)), List.take_append_drop]
  have hhead_len : (preZ.take (128 * n0) ++ (rem0 ++ rand64.take (128 - pos))).length = 128 * (n0 + 1) := by rw [List.length_append, hpref_len, hblk_len]; pm_omega
  have htake : full.take (128 * (n0 + 1)) = preZ.take (128 * n0) ++ (rem0 ++ rand64.take (128 - pos)) := by conv_lhs => rw [hfull_eq, ← hhead_len, List.take_left]
  refine ⟨by rw [hlen_full]; pm_omega, by conv_lhs => rw [hfull_eq, ← hhead_len, List.drop_left], ?_⟩
  rw [htake, chunks128_append n0 1 hpref_len (by simpa using hblk_len), chunks128_one hblk_len, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem sha512_append64_no_overflow_eq {preZ rand64 : List (BitVec 8)} (hrand : rand64.length = 64) (hpos : preZ.length % 128 < 64) :
    let n0 := preZ.length / 128; let full := preZ ++ rand64
    full.length / 128 = n0 ∧ full.take (128 * n0) = preZ.take (128 * n0) ∧ full.drop (128 * n0) = preZ.drop (128 * n0) ++ rand64 := by
  dsimp only; set n0 := preZ.length / 128; have hle : 128 * n0 ≤ preZ.length := by pm_omega
  have hlen : (preZ ++ rand64).length = 128 * n0 + (preZ.length % 128 + 64) := by simp [hrand]; pm_omega
  exact ⟨by rw [hlen]; pm_omega, List.take_append_of_le_length hle, List.drop_append_of_le_length hle⟩

private theorem clampScalarBytes_decomp {bs : List (BitVec 8)} (hlen : bs.length = 32) :
    [bs.getD 0 0#8 &&& 0xf8#8] ++ (((bs.drop 1).take 16).take 14) ++ ((bs.drop 15).take 16) ++ [(bs.getD 31 0#8 &&& 0x7f#8) ||| 0x40#8] = clampScalarBytes bs := by
  rcases list_len32_expand hlen with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩; rfl
private theorem xeddsaPrefixBytes_decomp :
    [0xfe#8] ++ leBytes64 (0xffffffffffffffff#64) ++ leBytes64 (0xffffffffffffffff#64) ++ (leBytes64 (0xffffffffffffffff#64)).take 7 ++ leBytes64 (0xffffffffffffffff#64) = xeddsaPrefixBytes := by decide
private theorem orr64_w32_of_lt64 {n : Nat} (hn : n < 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) ||| 274877907008#64)) = BitVec.ofNat 64 (64 + n) :=
  (by decide : ∀ k : Fin 64, BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val)) ||| 274877907008#64)) = BitVec.ofNat 64 (64 + k.val)) ⟨n, hn⟩
private theorem trunc8_ofNat64 (n : Nat) : BitVec.truncate 8 (BitVec.ofNat 64 n) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 64)]
private theorem and_ff_of_lt128 {n : Nat} (hn : n < 128) : BitVec.ofNat 64 n &&& 0xff#64 = BitVec.ofNat 64 n :=
  (by decide : ∀ k : Fin 128, BitVec.ofNat 64 k.val &&& 0xff#64 = BitVec.ofNat 64 k.val) ⟨n, hn⟩
private theorem and_align128_of_lt64 {n : Nat} (hn : n < 64) : BitVec.ofNat 64 n &&& 0x7fffffffffffff80#64 = 0#64 :=
  (by decide : ∀ k : Fin 64, BitVec.ofNat 64 k.val &&& 0x7fffffffffffff80#64 = 0#64) ⟨n, hn⟩
private theorem zext64_ofNat8_lt128 {n : Nat} (hn : n < 128) : (BitVec.ofNat 8 n).zeroExtend 64 = BitVec.ofNat 64 n :=
  (by decide : ∀ k : Fin 128, (BitVec.ofNat 8 k.val).zeroExtend 64 = BitVec.ofNat 64 k.val) ⟨n, hn⟩
private theorem zext32_ofNat8_toNat {n : Nat} (hn : n < 128) : ((BitVec.ofNat 8 n).zeroExtend 32).toNat = n :=
  (by decide : ∀ k : Fin 128, ((BitVec.ofNat 8 k.val).zeroExtend 32).toNat = k.val) ⟨n, hn⟩

private abbrev H1Cont (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp)
    (dqSk dqMsg dqTape : Dfrac) (outResultPtr privKeyPtr msgPtr nextPtr : BitVec 64)
    (sk : PrivateKey) (msg tape : List (BitVec 8)) (stackNeed : Nat) (rb0 : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  let nowLen := min tape.length 64
  ∀ rbM : MachineRegs, XeddsaMidRegs pl sk msg outResultPtr msgPtr rb0 rbM →
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + xeddsaMidOff)
      (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x530#64) (stackNeed - 0x530) ∗ xeddsaMidStack rb0.sp sk msg tape rb0 ∗
       ptsToUninit outResultPtr 24 ∗ PrivateKeyAt privKeyPtr dqSk sk ∗ ptsTo msgPtr dqMsg msg ∗
       ptsTo nextPtr dqTape (tape.take nowLen) ∗ CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗ Sha512HwStorageInv pl ∗ R) post

private abbrev H1Outer (pl : LinkPlacement) (dqSk dqTape : Dfrac) (outResultPtr privKeyPtr nextPtr : BitVec 64)
    (sk : PrivateKey) (tape : List (BitVec 8)) (rb0 : MachineRegs) (R : SepProp) : SepProp :=
  let sp := rb0.sp - 0x530#64; let nowLen := min tape.length 64
  ptsTo sp .full xeddsaSavedIvBytes ∗ ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
  ptsTo (sp + 0x060#64) .full (coinsDraw tape 64).1 ∗ ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
  ptsToUninit (sp + 0x0c0#64) 0x0a0 ∗ ptsTo (sp + 0x160#64) .full (xeddsaCapA sk) ∗ ptsToUninit (sp + 0x250#64) 0x280 ∗
  xeddsaSaveArea rb0.sp rb0 ∗ ptsToUninit outResultPtr 24 ∗ PrivateKeyAt privKeyPtr dqSk sk ∗
  ptsTo nextPtr dqTape (tape.take nowLen) ∗ CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗ Sha512HwStorageInv pl ∗ R

section Hash1Conts

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
  (hpl : KeygenCryptoPlacement pl) (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
  (hhw_bit : (hwcapVal &&& 2228224#64) ≠ 0#64)
  (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCalleeSpec hwcapVal 32 emp emp))
  {dqSk dqMsg dqTape : Dfrac} {outResultPtr privKeyPtr msgPtr nextPtr : BitVec 64}
  {sk : PrivateKey} {msg tape : List (BitVec 8)} {stackNeed : Nat} {rb0 rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
  (hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0) (h1328 : 0x530 ≤ rb0.sp.toNat) (hmsgLt : msg.length < 2 ^ 61)

include hpl hctx hhw_bit hhwcap hstack hsp h1328 hmsgLt

set_option maxHeartbeats 400000 in
private theorem xeddsa_finalize_234_ok
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = outResultPtr) (hx20 : rb.x20 = BitVec.ofNat 64 msg.length) (hx21 : rb.x21 = msgPtr)
    (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64) (hx24 : rb.x24 = (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64)
    (hsimd : Simd8Eq rb rb0) (hcont : H1Cont onExit pl ctx dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr nextPtr sk msg tape stackNeed rb0 R post) :
    let sp := rb0.sp - 0x530#64; let fullData := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg ++ (coinsDraw tape 64).1
    let blockLen := fullData.length / 128; let rem := fullData.drop (128 * blockLen)
    let st := (chunks128 blockLen (fullData.take (128 * blockLen))).foldl sha512CompressState sha512IV
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x234#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗ ptsTo (sp + 0x180#64) .full rem ∗
       ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 rem.length) (127 - rem.length) ∗
       ptsTo (sp + 0x1ff#64) .full [BitVec.ofNat 8 rem.length] ∗ ptsTo (sp + 0x200#64) .full (sha512StateBytes st) ∗
       ptsTo (sp + 0x240#64) .full (leBytes64 (BitVec.ofNat 64 blockLen) ++ leBytes64 0#64) ∗ ptsTo msgPtr dqMsg msg ∗
       H1Outer pl dqSk dqTape outResultPtr privKeyPtr nextPtr sk tape rb0 R) post := by
  dsimp only [H1Outer]; have hcode := ctx_code_xeddsa hctx; have v288 := hpl.ven_xeddsa_none (off := 0x0288)
  have hsp_lt := rb0.sp.isLt; set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := sp530_bnd h1328
  have hsp_al16 : sp.toNat % 16 = 0 := sp530_al16 hsp h1328
  set rand64 := (coinsDraw tape 64).1; have hrand_len : rand64.length = 64 := coinsDraw_fst_length tape 64
  have hcl_len : (clampScalarBytes sk.bytes.toList).length = 32 := (clampScalarBytes_props sk.bytes.toList_length).1
  set fullData := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg ++ rand64
  have hfd_len : fullData.length = 128 + msg.length := by simp [fullData, xeddsaPrefixBytes_length, hcl_len, hrand_len]; pm_omega
  set blockLen := fullData.length / 128; set rem := fullData.drop (128 * blockLen)
  set st := (chunks128 blockLen (fullData.take (128 * blockLen))).foldl sha512CompressState sha512IV
  have hrem_lt : rem.length < 128 := by simp [rem, blockLen]; pm_omega
  have hrb : { rb with sp := sp, x29 := rb0.sp - 0x60#64, x19 := outResultPtr, x20 := BitVec.ofNat 64 msg.length, x21 := msgPtr, x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64, x24 := (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64 } = rb := by
    dsimp only [sp] at hsp_rb ⊢; rw [← hsp_rb, ← hfp_rb, ← hx19, ← hx20, ← hx21, ← hx23, ← hx24]
  rw [← hrb]; refine reaches_materialize_frame ((sp + 0x180#64) + BitVec.ofNat 64 rem.length) (127 - rem.length) (by sep_perm) fun bufPad hpad_len => ?_
  set buf128 := rem ++ bufPad ++ [BitVec.ofNat 8 rem.length]; have hbuf128 : buf128.length = 128 := by simp [buf128, hpad_len]; pm_omega
  have hst_len : (sha512StateBytes st).length = 64 := sha512StateBytes_length st
  have hcnt_len : (leBytes64 (BitVec.ofNat 64 blockLen) ++ leBytes64 0#64).length = 16 := rfl
  have hm_buf := ptsTo_buf128_eq (sp + 0x180#64) hpad_len hrem_lt
  rw [show (sp + 0x180#64) + 0x7f#64 = sp + 0x1ff#64 by rw [BitVec.add_assoc]; rfl] at hm_buf; refine reaches_eq_frame hm_buf (by sep_perm) ?_
  have h250_segs := ptsToUninit_eq_segments [32, 272, 16, 32, 32, 16, 32, 16, 16, 16, 16, 16, 128] (sp + 0x250#64) (by decide)
  simp only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at h250_segs; sep_rw [Entails.of_eq h250_segs]
  sym_block to 0x288
  have ha : sp + 0x390#64 = (sp + 0x380#64) + 0x10#64 ∧ sp + 0x3b0#64 = (sp + 0x380#64) + 0x30#64 ∧ sp + 0x3d0#64 = (sp + 0x380#64) + 0x50#64 ∧
      sp + 0x3e0#64 = (sp + 0x380#64) + 0x60#64 ∧ sp + 0x410#64 = (sp + 0x400#64) + 0x10#64 ∧ sp + 0x420#64 = (sp + 0x400#64) + 0x20#64 ∧
      sp + 0x430#64 = (sp + 0x400#64) + 0x30#64 := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> pm_bv_omega
  rw [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2]
  refine reaches_eq_frame (merge_buf128_copy (sp + 0x380#64) hbuf128) (by sep_perm) ?_
  refine reaches_eq_frame (merge_st64_copy (sp + 0x400#64) (sha512StateBytes_length st)) (by sep_perm) ?_
  refine reaches_bupd_frame (sha512_hasher_pack_380 sp (st := st) (blockLen := blockLen) (sp530_off_bnd_bv hsp_bnd (by decide)) hrem_lt hpad_len (by pm_omega)) (by sep_perm) ?_
  have h250_bnd : (sp + 0x250#64).toNat + 32 ≤ 2 ^ 64 := sp530_off_bnd_bv hsp_bnd (by decide)
  sym_call (scalar_from_hash_sha512_atom_ok (onExit := onExit) hpl (sp + 0x250#64) (sp + 0x380#64) rem st blockLen (stackNeed := stackNeed - 0x530) (by pm_omega) hctx hhw_bit hhwcap)
  have hsimd := step_simd hcs hsimd
  demote_pts sp + 0x060#64, rand64, hrand_len; demote_pts sp + 0x180#64, buf128, hbuf128
  demote_pts sp + 0x200#64, sha512StateBytes st, sha512StateBytes_length st
  demote_pts_n sp + 0x240#64, leBytes64 (BitVec.ofNat 64 blockLen) ++ leBytes64 0#64, 16, rfl
  merge_u sp 384 128 64; merge_u sp 384 192 16; merge_u sp 624 272 208; merge_u sp 624 480 128
  have hr_eq : scalarFromSha512State st rem blockLen = xeddsaNonceR sk msg tape := scalarFromSha512State_stream_eq fullData
  rw [hr_eq, show pl.atomAddr xeddsaSignMultipartAtom.id + 0x28c#64 = pl.atomAddr xeddsaSignMultipartAtom.id + xeddsaMidOff from rfl]
  sym_bind_regs rbM
  refine Reaches.mono_pre ?_ (hcont rbM {
      sp_eq := rfl, fp_eq := rfl, x19_eq := rfl, x20_eq := rfl, x21_eq := rfl,
      x22_eq := (by dsimp only [rbM, sp]; pm_bv_omega), x23_eq := rfl, x24_eq := rfl,
      d8_eq := hsimd.1, d9_eq := hsimd.2.1, d10_eq := hsimd.2.2.1, d11_eq := hsimd.2.2.2.1, d12_eq := hsimd.2.2.2.2.1, d13_eq := hsimd.2.2.2.2.2.1, d14_eq := hsimd.2.2.2.2.2.2.1, d15_eq := hsimd.2.2.2.2.2.2.2 })
  unfold xeddsaMidStack; dsimp only [rbM, sp]; exact Entails.of_eq (by sep_perm)

set_option maxHeartbeats 400000 in
private theorem xeddsa_appendZ_overflow_1d0_ok
    (hpos_ge64 : 64 ≤ (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg).length % 128)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx8 : rb.x8 = BitVec.ofNat 64 ((xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg).length % 128))
    (hx19 : rb.x19 = outResultPtr) (hx20 : rb.x20 = BitVec.ofNat 64 msg.length) (hx21 : rb.x21 = msgPtr)
    (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64) (hx24 : rb.x24 = (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64)
    (hx25 : rb.x25 = (rb0.sp - 0x530#64) + 0x180#64) (hsimd : Simd8Eq rb rb0)
    (hcont : H1Cont onExit pl ctx dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr nextPtr sk msg tape stackNeed rb0 R post) :
    let sp := rb0.sp - 0x530#64; let preZ := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg
    let n0 := preZ.length / 128; let pos := preZ.length % 128; let rem0 := preZ.drop (128 * n0)
    let st0 := (chunks128 n0 (preZ.take (128 * n0))).foldl sha512CompressState sha512IV
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x1d0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗ ptsTo (sp + 0x180#64) .full rem0 ∗
       ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 pos) (127 - pos) ∗ ptsTo (sp + 0x1ff#64) .full [BitVec.ofNat 8 pos] ∗
       ptsTo (sp + 0x200#64) .full (sha512StateBytes st0) ∗ ptsTo (sp + 0x240#64) .full (leBytes64 (BitVec.ofNat 64 n0)) ∗
       ptsTo (sp + 0x248#64) .full (leBytes64 0#64) ∗ ptsTo msgPtr dqMsg msg ∗ H1Outer pl dqSk dqTape outResultPtr privKeyPtr nextPtr sk tape rb0 R) post := by
  dsimp only [H1Outer]; have hcode := ctx_code_xeddsa hctx
  have v1f0 := hpl.ven_xeddsa_none (off := 0x01f0); have v218 := hpl.ven_xeddsa_none (off := 0x0218); have v230 := hpl.ven_xeddsa_none (off := 0x0230)
  have hsp_lt := rb0.sp.isLt; set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := sp530_bnd h1328
  have hsp_al16 : sp.toNat % 16 = 0 := sp530_al16 hsp h1328
  set rand64 := (coinsDraw tape 64).1; have hrand_len : rand64.length = 64 := coinsDraw_fst_length tape 64
  have hcl_len : (clampScalarBytes sk.bytes.toList).length = 32 := (clampScalarBytes_props sk.bytes.toList_length).1
  set preZ := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg
  have hpreZ_len : preZ.length = 64 + msg.length := by simp [preZ, xeddsaPrefixBytes_length, hcl_len]; pm_omega
  set n0 := preZ.length / 128; set pos := preZ.length % 128; have hpos_lt : pos < 128 := Nat.mod_lt _ (by decide)
  set rem0 := preZ.drop (128 * n0); have hrem0_len : rem0.length = pos := by simp [rem0, n0, pos]; pm_omega
  set st0 := (chunks128 n0 (preZ.take (128 * n0))).foldl sha512CompressState sha512IV
  have hrb : { rb with sp := sp, x29 := rb0.sp - 0x60#64, x8 := BitVec.ofNat 64 pos, x19 := outResultPtr, x20 := BitVec.ofNat 64 msg.length, x21 := msgPtr, x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64, x24 := (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64, x25 := sp + 0x180#64 } = rb := by
    dsimp only [sp, pos, preZ] at hsp_rb hx8 hx25 ⊢; rw [← hx25, ← hsp_rb, ← hfp_rb, ← hx8, ← hx19, ← hx20, ← hx21, ← hx23, ← hx24]
  rw [← hrb]; demote_pts_n sp + 0x1ff#64, [BitVec.ofNat 8 pos], 1, rfl
  have hm_tail : (ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 pos) (127 - pos) ∗ ptsToUninit (sp + 0x1ff#64) 1) = ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 pos) (128 - pos) := by
    rw [show sp + 0x1ff#64 = ((sp + 0x180#64) + BitVec.ofNat 64 pos) + BitVec.ofNat 64 (127 - pos) by
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, show pos + (127 - pos) = 127 by pm_omega]; rfl,
        ← ptsToUninit_add (by pm_omega), show (127 - pos) + 1 = 128 - pos by pm_omega]
  refine reaches_eq_frame hm_tail (by sep_perm) ?_
  have hrand_addr : (sp + 0x060#64) + BitVec.ofNat 64 (128 - pos) = sp + BitVec.ofNat 64 (96 + (128 - pos)) := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have hrand_split := ptsTo_split_k (sp + 0x060#64) .full rand64 (128 - pos) (by pm_omega) (by rw [hrand_len]; exact bv_off_bnd hsp_bnd (by decide))
  rw [hrand_addr] at hrand_split; sep_rw [Entails.of_eq hrand_split]; sym_block to 0x1f0
  have hx0_1f0 : sp + BitVec.ofNat 64 (384 + pos) = (sp + 0x180#64) + BitVec.ofNat 64 pos := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 128#64) = BitVec.ofNat 64 128 from rfl, bv_sub64_ofNat (by pm_omega) (by decide), bv_sub64_ofNat (b := 64) (by pm_omega) (by pm_omega)]
  have htoNat_fill : (BitVec.ofNat 64 (128 - pos)).toNat = 128 - pos := by simp; pm_omega
  have hfill_len : (rand64.take (128 - pos)).length = (BitVec.ofNat 64 (128 - pos)).toNat := by rw [htoNat_fill]; simp [hrand_len]; pm_omega
  sep_rw [Entails.of_eq (show ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 pos) (128 - pos) = ptsToUninit (sp + BitVec.ofNat 64 (384 + pos)) (BitVec.ofNat 64 (128 - pos)).toNat by rw [htoNat_fill, hx0_1f0])]
  have hdst1_bnd : (sp + BitVec.ofNat 64 (384 + pos)).toNat + (BitVec.ofNat 64 (128 - pos)).toNat ≤ 2 ^ 64 := by rw [htoNat_fill]; exact bv_off_bnd_nat hsp_bnd (by pm_omega)
  have hsrc1_bnd : (sp + 0x060#64).toNat + (BitVec.ofNat 64 (128 - pos)).toNat ≤ 2 ^ 64 := by rw [htoNat_fill]; exact bv_off_bnd (off := 0x060#64) hsp_bnd (by change 96 + _ ≤ _; pm_omega)
  sym_call (memcpy_from_ctx hpl hctx .full (rand64.take (128 - pos)))
  have hsimd := step_simd hcs hsimd; sym_open_inv as ⟨_⟩; rw [hx0_1f0]
  set blk := rem0 ++ rand64.take (128 - pos); have hblk_len : blk.length = 128 := by simp [blk, hrem0_len, hrand_len]; pm_omega
  refine reaches_eq_frame (ptsTo_merge_at (sp + 0x180#64) .full rem0 (rand64.take (128 - pos)) pos hrem0_len (by simp [hrand_len]; pm_omega)) (by sep_perm) ?_
  sym_block to 0x218
  have hcc : decide ((BitVec.ofNat 64 n0).toNat + 1 < 18446744073709551616) = true := by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : n0 < 2 ^ 64)]; exact decide_eq_true (by pm_omega)
  rw [hcc, show (if true = true then (0#64 : BitVec 64) else 1#64) = 0#64 from rfl, ← BitVec.ofNat_add]
  sep_rw [Entails.of_eq (show ptsTo (sp + 0x200#64) .full (sha512StateBytes st0) = sha512StateAt (sp + 0x200#64) .full st0 from rfl)]
  sym_call (compress512_sym_ok (onExit := onExit) hpl.compress512 (ctx_compress512 hctx) hhw_bit hhwcap (sp + 0x200#64) (sp + 0x180#64) .full st0 blk 1)
  have hsimd := step_simd hcs hsimd; rw [chunks128_spec_eq (n := 1) (by pm_omega), chunks128_one hblk_len, List.foldl_cons, List.foldl_nil]
  demote_pts sp + 0x180#64, blk, hblk_len
  have hsplit_128 : ptsToUninit (sp + 0x180#64) 128 = (ptsToUninit (sp + 0x180#64) (pos - 64) ∗ ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 (pos - 64)) (127 - (pos - 64)) ∗ ptsToUninit (sp + 0x1ff#64) 1) := by
    rw [show (128 : Nat) = 127 + 1 from rfl, ptsToUninit_add (by decide), show (sp + 0x180#64) + 127#64 = sp + 0x1ff#64 by rw [BitVec.add_assoc]; rfl,
        show (127 : Nat) = (pos - 64) + (127 - (pos - 64)) by pm_omega, ptsToUninit_add (by pm_omega), Nat.add_sub_cancel_left, sepConj_assoc]
  sep_rw [Entails.of_eq hsplit_128]; sym_block to 0x230
  rw [and_align128_of_lt64 (by pm_omega), BitVec.add_zero, trunc8_ofNat64]
  have htoNat_remZ : (BitVec.ofNat 64 (pos - 64)).toNat = pos - 64 := by simp; pm_omega
  have hremZ_len : (rand64.drop (128 - pos)).length = (BitVec.ofNat 64 (pos - 64)).toNat := by rw [htoNat_remZ]; simp [hrand_len]; pm_omega
  sep_rw [Entails.of_eq (show ptsToUninit (sp + 0x180#64) (pos - 64) = ptsToUninit (sp + 0x180#64) (BitVec.ofNat 64 (pos - 64)).toNat by rw [htoNat_remZ])]
  have hdst2_bnd : (sp + 0x180#64).toNat + (BitVec.ofNat 64 (pos - 64)).toNat ≤ 2 ^ 64 := by rw [htoNat_remZ]; exact bv_off_bnd (off := 0x180#64) hsp_bnd (by change 384 + _ ≤ _; pm_omega)
  have hsrc2_bnd : (sp + BitVec.ofNat 64 (96 + (128 - pos))).toNat + (BitVec.ofNat 64 (pos - 64)).toNat ≤ 2 ^ 64 := by rw [htoNat_remZ]; exact bv_off_bnd_nat hsp_bnd (by pm_omega)
  sym_call (memcpy_from_ctx hpl hctx .full (rand64.drop (128 - pos)))
  have hsimd := step_simd hcs hsimd; sym_open_inv as ⟨_⟩; refine reaches_eq_frame hrand_split.symm (by sep_perm) ?_
  have hm_cnt := ptsTo_merge_cnt16 (sp + 0x240#64) (BitVec.ofNat 64 (n0 + 1)) 0#64
  rw [show (sp + 0x240#64) + 8#64 = sp + 0x248#64 by rw [BitVec.add_assoc]; rfl] at hm_cnt; refine reaches_eq_frame hm_cnt (by sep_perm) ?_
  obtain ⟨hdiv_eq, hdrop_eq, hst_eq⟩ := sha512_append64_overflow_eq (preZ := preZ) hrand_len hpos_ge64; sym_bind_regs rbCur
  refine Reaches.mono_pre ?_ (xeddsa_finalize_234_ok hpl hctx hhw_bit hhwcap hstack hsp h1328 hmsgLt (rb := rbCur) rfl rfl rfl rfl rfl rfl rfl hsimd hcont)
  dsimp only [rbCur, sp, preZ, rand64, sha512StateAt, H1Outer] at *
  have hrem_drop_len : ((coinsDraw tape 64).1.drop (128 - pos)).length = pos - 64 := by rw [List.length_drop, coinsDraw_fst_length]; pm_omega
  rw [hdiv_eq, hdrop_eq, hst_eq, hrem_drop_len]; exact Entails.of_eq (by sep_perm)

set_option maxHeartbeats 400000 in
private theorem xeddsa_msg_ge64_tail_18c_ok
    (hmsg_ge64 : 64 ≤ msg.length) (hmsgBnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = outResultPtr) (hx20 : rb.x20 = BitVec.ofNat 64 msg.length) (hx21 : rb.x21 = msgPtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 ((msg.length - 64) % 128)) (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64)
    (hx24 : rb.x24 = (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64) (hx25 : rb.x25 = (rb0.sp - 0x530#64) + 0x180#64)
    (hx26 : rb.x26 = msgPtr + 0x40#64) (hx27 : rb.x27 = BitVec.ofNat 64 (128 * ((msg.length - 64) / 128))) (hsimd : Simd8Eq rb rb0)
    (hcont : H1Cont onExit pl ctx dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr nextPtr sk msg tape stackNeed rb0 R post) :
    let sp := rb0.sp - 0x530#64; let preZ := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg
    let nb := (msg.length - 64) / 128; let stMid := (chunks128 (1 + nb) (preZ.take (128 * (1 + nb)))).foldl sha512CompressState sha512IV
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x18c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗ ptsToUninit (sp + 0x180#64) 127 ∗ ptsTo (sp + 0x1ff#64) .full [0#8] ∗
       ptsTo (sp + 0x200#64) .full (sha512StateBytes stMid) ∗ ptsTo (sp + 0x240#64) .full (leBytes64 (BitVec.ofNat 64 (1 + nb))) ∗
       ptsTo (sp + 0x248#64) .full (leBytes64 0#64) ∗ ptsTo msgPtr dqMsg (msg.take 64) ∗ ptsTo (msgPtr + 0x40#64) dqMsg (msg.drop 64) ∗
       H1Outer pl dqSk dqTape outResultPtr privKeyPtr nextPtr sk tape rb0 R) post := by
  dsimp only [H1Outer]; have hcode := ctx_code_xeddsa hctx; have v1a0 := hpl.ven_xeddsa_none (off := 0x01a0)
  have hsp_lt := rb0.sp.isLt; set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := sp530_bnd h1328
  have hsp_al16 : sp.toNat % 16 = 0 := sp530_al16 hsp h1328
  set rand64 := (coinsDraw tape 64).1; have hrand_len : rand64.length = 64 := coinsDraw_fst_length tape 64
  have hcl_len : (clampScalarBytes sk.bytes.toList).length = 32 := (clampScalarBytes_props sk.bytes.toList_length).1
  set preZ := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg
  have hpreZ_len : preZ.length = 64 + msg.length := by simp [preZ, xeddsaPrefixBytes_length, hcl_len]; pm_omega
  set nb := (msg.length - 64) / 128; set pos := (msg.length - 64) % 128; have hpos_lt : pos < 128 := Nat.mod_lt _ (by decide)
  have hn0_eq : preZ.length / 128 = 1 + nb := by pm_omega
  have hpos_eq : preZ.length % 128 = pos := by pm_omega
  set rest := msg.drop 64; have hrest_len : rest.length = msg.length - 64 := by simp [rest]
  set rem0 := rest.drop (128 * nb); have hrem0_len : rem0.length = pos := by simp [rem0, hrest_len, nb, pos]; pm_omega
  have hrem0_eq_preZ : rem0 = preZ.drop (128 * (1 + nb)) := by
    obtain ⟨hn_eq, _, hdr⟩ := sha512Stream0_ge64_eq xeddsaPrefixBytes_length hcl_len hmsg_ge64 sha512IV; rw [hn_eq] at hdr; simpa [rem0, rest, preZ, nb] using hdr
  have hrb : { rb with sp := sp, x29 := rb0.sp - 0x60#64, x19 := outResultPtr, x20 := BitVec.ofNat 64 msg.length, x21 := msgPtr, x22 := BitVec.ofNat 64 pos, x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64, x24 := (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64, x25 := sp + 0x180#64, x26 := msgPtr + 0x40#64, x27 := BitVec.ofNat 64 (128 * nb) } = rb := by
    dsimp only [sp, nb, pos] at hsp_rb hx22 hx25 hx27 ⊢; rw [← hx25, ← hx26, ← hsp_rb, ← hfp_rb, ← hx19, ← hx20, ← hx21, ← hx22, ← hx23, ← hx24, ← hx27]
  rw [← hrb]; demote_pts_n sp + 0x1ff#64, [0#8], 1, rfl
  have hsp180_split : ptsToUninit (sp + 0x180#64) 127 = (ptsToUninit (sp + 0x180#64) pos ∗ ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 pos) (127 - pos)) := by
    conv_lhs => rw [show (127 : Nat) = pos + (127 - pos) by pm_omega, ptsToUninit_add (by pm_omega)]
  sep_rw [Entails.of_eq hsp180_split]
  have hrest_split := ptsTo_split_k (msgPtr + 0x40#64) dqMsg rest (128 * nb) (by pm_omega) (by rw [hrest_len]; exact bv_off_bnd (off := 0x40#64) hmsgBnd (by change 64 + _ ≤ _; pm_omega))
  rw [show (msgPtr + 0x40#64) + BitVec.ofNat 64 (128 * nb) = msgPtr + BitVec.ofNat 64 (64 + 128 * nb) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at hrest_split
  sep_rw [Entails.of_eq hrest_split]; sym_block to 0x1a0; rw [trunc8_ofNat64]
  have htoNat_pos : (BitVec.ofNat 64 pos).toNat = pos := by simp; pm_omega
  sep_rw [Entails.of_eq (show ptsToUninit (sp + 0x180#64) pos = ptsToUninit (sp + 0x180#64) (BitVec.ofNat 64 pos).toNat by rw [htoNat_pos])]
  have h180_pos_bnd : (sp + 0x180#64).toNat + (BitVec.ofNat 64 pos).toNat ≤ 2 ^ 64 := by rw [htoNat_pos]; exact bv_off_bnd (off := 0x180#64) hsp_bnd (by change 384 + _ ≤ _; pm_omega)
  have hsrc_pos_bnd : (msgPtr + BitVec.ofNat 64 (64 + 128 * nb)).toNat + (BitVec.ofNat 64 pos).toNat ≤ 2 ^ 64 := by rw [htoNat_pos]; exact bv_off_bnd_nat hmsgBnd (by pm_omega)
  sym_call (memcpy_from_ctx hpl hctx dqMsg rem0); have hsimd := step_simd hcs hsimd; sym_open_inv as ⟨_⟩
  refine reaches_eq_frame hrest_split.symm (by sep_perm) (reaches_eq_frame (ptsTo_split_k msgPtr dqMsg msg 64 hmsg_ge64 hmsgBnd).symm (by sep_perm) ?_)
  sym_block to 0x1ac; rw [zext64_ofNat8_lt128 hpos_lt]; sym_branch hbr_pos
  · have hpos_ge64 : 64 ≤ pos := by
      rw [decide_eq_true_iff, BitVec.lt_def] at hbr_pos; change 63 < ((BitVec.ofNat 8 pos).zeroExtend 32).toNat at hbr_pos
      rw [zext32_ofNat8_toNat hpos_lt] at hbr_pos; pm_omega
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_ (xeddsa_appendZ_overflow_1d0_ok hpl hctx hhw_bit hhwcap hstack hsp h1328 hmsgLt (by rw [hpos_eq]; exact hpos_ge64)
      (rb := rbCur) rfl rfl (by dsimp [rbCur]; rw [hpos_eq]) rfl rfl rfl rfl rfl rfl hsimd hcont)
    dsimp only [rbCur, sp, preZ, rand64, H1Outer] at *; rw [hn0_eq, hpos_eq, ← hrem0_eq_preZ]; exact Entails.of_eq (by sep_perm)
  · have hpos_lt64 : pos < 64 := by
      rw [decide_eq_false_iff_not, BitVec.lt_def] at hbr_pos; change ¬ (63 < ((BitVec.ofNat 8 pos).zeroExtend 32).toNat) at hbr_pos
      rw [zext32_ofNat8_toNat hpos_lt] at hbr_pos; pm_omega
    have ha_pos : sp + BitVec.ofNat 64 (384 + pos) = (sp + 0x180#64) + BitVec.ofNat 64 pos := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    have ha_pos32 : sp + BitVec.ofNat 64 (384 + pos + 32) = (sp + BitVec.ofNat 64 (384 + pos)) + 0x20#64 := by rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    have hsplit_z : ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 pos) (127 - pos) =
        (ptsToUninit (sp + BitVec.ofNat 64 (384 + pos)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (384 + pos + 32)) 32 ∗ ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 (64 + pos)) (127 - (64 + pos))) := by
      conv_lhs => rw [show (127 - pos : Nat) = 32 + (32 + (127 - (64 + pos))) by pm_omega, ptsToUninit_add (by pm_omega), ptsToUninit_add (by pm_omega)]
      rw [show ((sp + 0x180#64) + BitVec.ofNat 64 pos) + 0x20#64 + 0x20#64 = (sp + 0x180#64) + BitVec.ofNat 64 (64 + pos) by
            rw [BitVec.add_assoc (sp + 0x180#64), BitVec.add_assoc (sp + 0x180#64), ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 2; pm_omega,
          ha_pos32, ha_pos]
    sep_rw [Entails.of_eq hsplit_z]; demote_pts_n sp + 0x1ff#64, [BitVec.ofNat 8 pos], 1, rfl
    sym_block to 0x1cc; sym_step
    rw [ha_pos32, ha_pos, readSlice_pair32 0 (by pm_omega), readSlice_pair32 32 (by pm_omega), orr64_w32_of_lt64 hpos_lt64, trunc8_ofNat64]
    have hm_remZ : (ptsTo (sp + 0x180#64) .full rem0 ∗ ptsTo ((sp + 0x180#64) + BitVec.ofNat 64 pos) .full ((rand64.drop 0).take 32) ∗
        ptsTo (((sp + 0x180#64) + BitVec.ofNat 64 pos) + 0x20#64) .full ((rand64.drop 32).take 32)) = ptsTo (sp + 0x180#64) .full (rem0 ++ rand64) := by
      rw [ptsTo_merge_at _ .full _ _ 32 (by simp [hrand_len]) (by simp [hrand_len]), List.drop_zero, List.take_of_length_le (by simp [hrand_len] : (rand64.drop 32).length ≤ 32),
          List.take_append_drop, ptsTo_merge_at (sp + 0x180#64) .full rem0 rand64 pos hrem0_len (by rw [hrand_len]; pm_omega)]
    have hm_cnt := ptsTo_merge_cnt16 (sp + 0x240#64) (BitVec.ofNat 64 (1 + nb)) 0#64
    rw [show (sp + 0x240#64) + 8#64 = sp + 0x248#64 by rw [BitVec.add_assoc]; rfl] at hm_cnt
    refine reaches_eq_frame hm_remZ (by sep_perm) (reaches_eq_frame hm_cnt (by sep_perm) ?_)
    obtain ⟨hdiv_eq, htake_eq, hdrop_eq⟩ := sha512_append64_no_overflow_eq (preZ := preZ) hrand_len (by rw [hpos_eq]; exact hpos_lt64)
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_ (xeddsa_finalize_234_ok hpl hctx hhw_bit hhwcap hstack hsp h1328 hmsgLt (rb := rbCur) rfl rfl rfl rfl rfl rfl rfl hsimd hcont)
    dsimp only [rbCur, sp, preZ, rand64, H1Outer] at *
    rw [hdiv_eq, htake_eq, hdrop_eq, hn0_eq, ← hrem0_eq_preZ, show (rem0 ++ (coinsDraw tape 64).1).length = 64 + pos by simp [hrem0_len, coinsDraw_fst_length]; pm_omega]
    exact Entails.of_eq (by sep_perm)

set_option maxHeartbeats 400000 in
private theorem xeddsa_msg_ge64_120_ok
    (hmsg_ge64 : 64 ≤ msg.length) (hmsgBnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = outResultPtr) (hx20 : rb.x20 = BitVec.ofNat 64 msg.length) (hx21 : rb.x21 = msgPtr)
    (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64) (hx24 : rb.x24 = (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64)
    (hx25 : rb.x25 = (rb0.sp - 0x530#64) + 0x180#64) (hsimd : Simd8Eq rb rb0)
    (hcont : H1Cont onExit pl ctx dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr nextPtr sk msg tape stackNeed rb0 R post) :
    let sp := rb0.sp - 0x530#64
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x120#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗
       ptsTo (sp + 0x180#64) .full (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList) ∗ ptsToUninit (sp + 0x1c0#64) 64 ∗
       ptsTo (sp + 0x200#64) .full (sha512StateBytes sha512IV) ∗ ptsTo (sp + 0x240#64) .full (leBytes64 0#64) ∗
       ptsTo (sp + 0x248#64) .full (leBytes64 0#64) ∗ ptsTo msgPtr dqMsg msg ∗ H1Outer pl dqSk dqTape outResultPtr privKeyPtr nextPtr sk tape rb0 R) post := by
  dsimp only [H1Outer]; have hcode := ctx_code_xeddsa hctx
  have v14c := hpl.ven_xeddsa_none (off := 0x014c); have v188 := hpl.ven_xeddsa_none (off := 0x0188)
  have hsp_lt := rb0.sp.isLt; set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := sp530_bnd h1328
  have hsp_al16 : sp.toNat % 16 = 0 := sp530_al16 hsp h1328
  have hcl_len : (clampScalarBytes sk.bytes.toList).length = 32 := (clampScalarBytes_props sk.bytes.toList_length).1
  have hrb : { rb with sp := sp, x29 := rb0.sp - 0x60#64, x19 := outResultPtr, x20 := BitVec.ofNat 64 msg.length, x21 := msgPtr, x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64, x24 := (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64, x25 := sp + 0x180#64 } = rb := by
    dsimp only [sp] at hsp_rb hx25 ⊢; rw [← hx25, ← hsp_rb, ← hfp_rb, ← hx19, ← hx20, ← hx21, ← hx23, ← hx24]
  rw [← hrb]; sep_rw [Entails.of_eq (ptsTo_split_k msgPtr dqMsg msg 64 hmsg_ge64 hmsgBnd)]
  have htake64_len : (msg.take 64).length = 64 := by simp; pm_omega
  split_uninit sp 448 32 32; sym_block to 0x14c
  rw [readSlice_pair32 0 (by pm_omega), readSlice_pair32 32 (by pm_omega), show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
  set blk0 := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg.take 64
  have hblk0_len : blk0.length = 128 := by simp [blk0, xeddsaPrefixBytes_length, hcl_len, htake64_len]
  have hm_blk0 : (ptsTo (sp + 0x180#64) .full (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList) ∗
      ptsTo (sp + 0x1c0#64) .full (((msg.take 64).drop 0).take 32) ∗ ptsTo (sp + 0x1e0#64) .full (((msg.take 64).drop 32).take 32)) = ptsTo (sp + 0x180#64) .full blk0 := by
    rw [show sp + 0x1e0#64 = (sp + 0x1c0#64) + 32#64 by rw [BitVec.add_assoc]; rfl,
        ptsTo_merge_at (sp + 0x1c0#64) .full _ _ 32 (by simp [htake64_len]) (by simp [htake64_len]), List.drop_zero,
        List.take_of_length_le (by simp [htake64_len] : ((msg.take 64).drop 32).length ≤ 32), List.take_append_drop,
        show sp + 0x1c0#64 = (sp + 0x180#64) + 64#64 by rw [BitVec.add_assoc]; rfl,
        ptsTo_merge_at (sp + 0x180#64) .full _ _ 64 (by simp [xeddsaPrefixBytes_length, hcl_len]) (by rw [htake64_len]; decide)]
  refine reaches_eq_frame hm_blk0 (by sep_perm) ?_
  sep_rw [Entails.of_eq (show ptsTo (sp + 0x200#64) .full (sha512StateBytes sha512IV) = sha512StateAt (sp + 0x200#64) .full sha512IV from rfl)]
  sym_call (compress512_sym_ok (onExit := onExit) hpl.compress512 (ctx_compress512 hctx) hhw_bit hhwcap (sp + 0x200#64) (sp + 0x180#64) .full sha512IV blk0 1)
  have hsimd := step_simd hcs hsimd; rw [chunks128_spec_eq (n := 1) (by pm_omega), chunks128_one hblk0_len, List.foldl_cons, List.foldl_nil]
  demote_pts sp + 0x180#64, blk0, hblk0_len; split_uninit sp 384 127 1; sym_block to 0x164
  rw [bv_sub64_ofNat (b := 64) hmsg_ge64 (by pm_omega), bv_lsr7_eq (by pm_omega), bv_and_align128_eq (by pm_omega), bv_and_mod128_eq (by pm_omega), show BitVec.truncate 8 0#64 = 0#8 from rfl]
  set nb := (msg.length - 64) / 128
  obtain ⟨hn0_eq, hfold_eq, _⟩ := sha512Stream0_ge64_eq xeddsaPrefixBytes_length hcl_len hmsg_ge64 sha512IV
  sym_branch hbr_nb
  · have hnb0 : (msg.length - 64) / 128 = 0 := by have h := congrArg BitVec.toNat (beq_iff_eq.mp hbr_nb); simp only [nb, BitVec.toNat_ofNat] at h; pm_omega
    have hst0_eq : sha512CompressState sha512IV blk0 = (chunks128 (1 + (msg.length - 64) / 128) ((xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg).take (128 * (1 + (msg.length - 64) / 128)))).foldl sha512CompressState sha512IV := by
      rw [← hn0_eq, ← hfold_eq, hnb0, chunks128_zero, List.foldl_nil]
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_ (xeddsa_msg_ge64_tail_18c_ok hpl hctx hhw_bit hhwcap hstack hsp h1328 hmsgLt hmsg_ge64 hmsgBnd (rb := rbCur) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd hcont)
    dsimp only [rbCur, sp, sha512StateAt, H1Outer] at *; rw [hst0_eq, hnb0, show BitVec.ofNat 64 (1 + 0) = 1#64 from rfl]; exact Entails.of_eq (by sep_perm)
  · have hmid_split := ptsTo_split_k (msgPtr + 0x40#64) dqMsg (msg.drop 64) (128 * nb) (by simp; pm_omega) (by simp; exact bv_off_bnd (off := 0x40#64) hmsgBnd (by change 64 + _ ≤ _; pm_omega))
    sep_rw [Entails.of_eq hmid_split]; sym_block to 0x188
    have hcc : decide (1 + (BitVec.ofNat 64 nb).toNat < 18446744073709551616) = true := by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : nb < 2 ^ 64)]; exact decide_eq_true (by pm_omega)
    rw [hcc, show (if true = true then (0#64 : BitVec 64) else 1#64) = 0#64 from rfl, ← BitVec.ofNat_add]
    have hmid_len : ((msg.drop 64).take (128 * nb)).length = 128 * nb := by simp; pm_omega
    sym_call (compress512_sym_ok (onExit := onExit) hpl.compress512 (ctx_compress512 hctx) hhw_bit hhwcap (sp + 0x200#64) (msgPtr + 0x40#64) dqMsg (sha512CompressState sha512IV blk0) ((msg.drop 64).take (128 * nb)) nb)
    have hsimd := step_simd hcs hsimd; rw [chunks128_spec_eq (n := nb) hmid_len]
    refine reaches_eq_frame hmid_split.symm (by sep_perm) ?_; sym_bind_regs rbCur
    refine Reaches.mono_pre ?_ (xeddsa_msg_ge64_tail_18c_ok hpl hctx hhw_bit hhwcap hstack hsp h1328 hmsgLt hmsg_ge64 hmsgBnd (rb := rbCur) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd hcont)
    dsimp only [rbCur, sp, sha512StateAt, blk0, H1Outer] at *; rw [← hn0_eq, ← hfold_eq]; exact Entails.of_eq (by sep_perm)

end Hash1Conts

set_option maxHeartbeats 400000 in
private theorem xeddsa_sign_hash1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl) (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) (hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCalleeSpec hwcapVal 32 emp emp))
    {dqSk dqMsg dqTape : Dfrac} {outResultPtr privKeyPtr msgPtr coinsPtr nextPtr : BitVec 64}
    {sk : PrivateKey} {msg tape : List (BitVec 8)} {stackNeed : Nat} {rb0 : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0)
    (hx0 : rb0.x0 = outResultPtr) (hx1 : rb0.x1 = privKeyPtr) (hx2 : rb0.x2 = msgPtr) (hx3 : rb0.x3 = BitVec.ofNat 64 msg.length) (hx4 : rb0.x4 = coinsPtr)
    (hmsgLt : msg.length < 2 ^ 61) (hmsgBnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (hcont : H1Cont onExit pl ctx dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr nextPtr sk msg tape stackNeed rb0 R post) :
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗ ptsToUninit outResultPtr 24 ∗ PrivateKeyAt privKeyPtr dqSk sk ∗
       ptsTo msgPtr dqMsg msg ∗ CoinsState pl dqTape nextPtr tape ∗ Sha512HwStorageInv pl ∗ R) post := by
  have hcode := ctx_code_xeddsa hctx
  have v078 := hpl.ven_xeddsa_none (off := 0x0078); have v084 := hpl.ven_xeddsa_none (off := 0x0084)
  have v098 := hpl.ven_xeddsa_none (off := 0x0098); have v0a4 := hpl.ven_xeddsa_none (off := 0x00a4); have v10c := hpl.ven_xeddsa_none (off := 0x010c)
  have hcurve := curve25519_holds hpl.curve25519; have hctx_curve := ctx_curve25519 hctx
  have hctx_ed : ctx ⊢ EdwardsLoadedCtx pl := Entails.trans hctx_curve (curve25519LoadedCtx_edwards pl)
  have hsk_len : sk.bytes.toList.length = 32 := sk.bytes.toList_length
  have hcl_len : (clampScalarBytes sk.bytes.toList).length = 32 := (clampScalarBytes_props hsk_len).1
  unfold PrivateKeyAt; sym_open_inv as ⟨hprivBnd⟩
  have hrb0 : { rb0 with x0 := outResultPtr, x1 := privKeyPtr, x2 := msgPtr, x3 := BitVec.ofNat 64 msg.length, x4 := coinsPtr } = rb0 := by rw [← hx0, ← hx1, ← hx2, ← hx3, ← hx4]
  rw [← hrb0]; sym_stack_alloc 0x530; have h1328 : 0x530 ≤ rb0.sp.toNat := by pm_omega
  have hsp_lt := rb0.sp.isLt; set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := sp530_bnd h1328
  have hsp_al16 : sp.toNat % 16 = 0 := sp530_al16 hsp h1328
  have hsp_al96 : (rb0.sp - 0x60#64).toNat % 16 = 0 := bv_sub_al16 hsp (by pm_omega)
  have hsimd : Simd8Eq rb0 rb0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hinit_segs := ptsToUninit_eq_segments [8, 56, 1, 16, 14, 1, 32, 32, 32, 160, 32, 208, 640, 16, 16, 16, 16, 16, 16] sp (by decide)
  simp only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at hinit_segs; sep_rw [Entails.of_eq hinit_segs]
  have hsa : sp + 1232#64 = rb0.sp - 0x60#64 ∧ sp + 1248#64 = (rb0.sp - 0x60#64) + 0x10#64 ∧ sp + 1264#64 = (rb0.sp - 0x60#64) + 0x20#64 ∧
      sp + 1280#64 = (rb0.sp - 0x60#64) + 0x30#64 ∧ sp + 1296#64 = (rb0.sp - 0x60#64) + 0x40#64 ∧ sp + 1312#64 = (rb0.sp - 0x60#64) + 0x50#64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [sp] <;> pm_bv_omega
  rw [hsa.1, hsa.2.1, hsa.2.2.1, hsa.2.2.2.1, hsa.2.2.2.2.1, hsa.2.2.2.2.2]; sym_block to 0x20
  rw [show (rb0.sp - 0x60#64) - 0x4d0#64 = sp by dsimp [sp]; pm_bv_omega]
  refine reaches_eq_frame (xeddsaSaveArea_of_pairs rb0.sp rb0) (by sep_perm) ?_; sym_block to 0x60; rw [readSlice_16 1 (by pm_omega)]
  have hsk1_split := ptsTo_split_k (sp + 65#64) .full ((sk.bytes.toList.drop 1).take 16) 14 (by simp [hsk_len]) (by rw [List.length_take, List.length_drop, hsk_len]; exact bv_off_bnd (off := 65#64) (len := 16) hsp_bnd (by decide))
  rw [show (sp + 65#64) + 14#64 = sp + 79#64 by rw [BitVec.add_assoc]; rfl] at hsk1_split; sep_rw [Entails.of_eq hsk1_split]
  demote_pts_n sp + 79#64, ((sk.bytes.toList.drop 1).take 16).drop 14, 2, (by simp [hsk_len]); merge_u sp 79 2 14
  sym_block to 0x78
  rw [readSlice_16 15 (by pm_omega), readSlice_byte_getD (by pm_omega : 0 < sk.bytes.toList.length), readSlice_byte_getD (by pm_omega : 31 < sk.bytes.toList.length), clamp_and_f8_u8, clamp_bfxil_u8]
  have hm_clamp : (ptsTo (sp + 64#64) .full [sk.bytes.toList.getD 0 0#8 &&& 0xf8#8] ∗ ptsTo (sp + 65#64) .full (((sk.bytes.toList.drop 1).take 16).take 14) ∗
      ptsTo (sp + 79#64) .full ((sk.bytes.toList.drop 15).take 16) ∗ ptsTo (sp + 95#64) .full [((sk.bytes.toList.getD 31 0#8) &&& 0x7f#8) ||| 0x40#8]) =
      ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) := by
    rw [show sp + 65#64 = (sp + 64#64) + 1#64 by rw [BitVec.add_assoc]; rfl, show sp + 79#64 = (sp + 64#64) + 15#64 by rw [BitVec.add_assoc]; rfl,
        show sp + 95#64 = (sp + 64#64) + 31#64 by rw [BitVec.add_assoc]; rfl, ← sepConj_assoc, ← sepConj_assoc,
        ptsTo_merge_at (sp + 64#64) .full _ _ 1 rfl (by simp [hsk_len]), ptsTo_merge_at (sp + 64#64) .full _ _ 15 (by simp [hsk_len]) (by simp [hsk_len]),
        ptsTo_merge_at (sp + 64#64) .full _ _ 31 (by simp [hsk_len]) (by simp), clampScalarBytes_decomp hsk_len]
  refine reaches_eq_frame hm_clamp (by sep_perm) ?_; demote_pts_n sp, leBytes64 0#64, 8, rfl
  refine reaches_eq_frame (ptsToUninit_add (addr := sp) (m := 8) (n := 56) (by decide)).symm (by sep_perm) ?_
  demote_pts_n sp + 96#64, leBytes128 0#128 ++ leBytes128 0#128, 32, rfl
  demote_pts_n sp + 128#64, leBytes128 0#128 ++ leBytes128 0#128, 32, rfl; merge_u sp 96 32 32
  have h60_bnd : (sp + 0x060#64).toNat + 64 ≤ 2 ^ 64 := sp530_off_bnd_bv hsp_bnd (by decide)
  sym_call (ratchet_coins_fill_bytes_uninit_sym_ok (onExit := onExit) dqTape (sp + 0x060#64) nextPtr 64 tape hpl.coins (ctx_coins hctx))
  have hsimd := step_simd hcs hsimd; sym_block to 0x84
  have h40_bnd : (sp + 0x040#64).toNat + 32 ≤ 2 ^ 64 := sp530_off_bnd_bv hsp_bnd (by decide)
  have ha0_bnd : (sp + 0x0a0#64).toNat + 32 ≤ 2 ^ 64 := sp530_off_bnd_bv hsp_bnd (by decide)
  sym_call (hcurve.scalar_from_bytes_mod_order_ok (onExit := onExit) (sp + 0x040#64) (sp + 0x0a0#64) .full (clampScalarBytes sk.bytes.toList) hctx_curve)
  have hsimd := step_simd hcs hsimd; refine reaches_eq_frame (show ctx = ctx from rfl) (by sep_perm) ?_
  refine reaches_intro_ctx_entails (hcurve.edwards.basepoint_table_ptr_ok hctx_ed) ?_; sym_block to 0x98
  refine reaches_drop_frame (A := ptsToU64 (pl.symAddr ed25519BasepointTableSym) .discarded (pl.symAddr ed25519BasepointTableInnerSym)) (by sep_perm) ?_
  rw [hpl.curve25519.edwards.sym_bp_table_inner]; have hscalarA_len := xeddsaScalarA_length sk
  have hscalarA_lt : leBytesToNat (xeddsaScalarA sk) < 2 ^ 255 := lt_trans (leBytesToNat_xeddsaScalarA_lt sk) edOrderL_lt_two_pow_255
  have hc0_bnd : (sp + 0x0c0#64).toNat + 160 ≤ 2 ^ 64 := sp530_off_bnd_bv hsp_bnd (by decide)
  sym_call (hcurve.edwards.scalar_mul_basepoint_table_ok (onExit := onExit) (sp + 0x0c0#64) (sp + 0x0a0#64) .full (xeddsaScalarA sk) hctx_ed)
  have hsimd := step_simd hcs hsimd; sym_open_inv as ⟨edPt, hEdValid⟩; sym_block to 0xa4
  have h160_bnd : (sp + 0x160#64).toNat + 32 ≤ 2 ^ 64 := sp530_off_bnd_bv hsp_bnd (by decide)
  sym_call (hcurve.edwards.compress_ok (onExit := onExit) (sp + 0x160#64) (sp + 0x0c0#64) .full edPt (edSmul (leBytesToNat (xeddsaScalarA sk)) edBasepoint) hctx_ed)
  have hsimd := step_simd hcs hsimd; rw [show encodeEd (edSmul (leBytesToNat (xeddsaScalarA sk)) edBasepoint) = xeddsaCapA sk from rfl]
  demote_pts sp + 0x0c0#64, ed51Bytes edPt, length_ed51Bytes edPt; refine reaches_eq_frame (show ctx = ctx from rfl) (by sep_perm) ?_
  refine reaches_intro_ctx_entails (Entails.trans (ctx_ro_sha512IV hctx) (roData_cliSha512IV_ptsTo pl)) ?_
  have hiv_len : (sha512StateBytes sha512IV).length = 64 := sha512StateBytes_length sha512IV; have hcapA_len := xeddsaCapA_length sk
  sep_rw [Entails.of_eq (ptsToUninit_add (addr := sp) (m := 32) (n := 32) (by decide))]
  have h384_segs := ptsToUninit_eq_segments [1, 8, 8, 8, 7, 32, 64, 32, 32, 8, 8] (sp + 0x180#64) (by decide)
  simp only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at h384_segs; sep_rw [Entails.of_eq h384_segs]
  sym_block to 0xf4; refine reaches_drop_frame (A := ptsTo (pl.atomAddr cliSha512IvAtom.id) .discarded (sha512StateBytes sha512IV)) (by sep_perm) ?_
  have hff_split := ptsTo_split_k (sp + 401#64) .full (leBytes64 0xffffffffffffffff#64) 7 (by decide) (by exact bv_off_bnd hsp_bnd (by decide))
  rw [show (sp + 401#64) + 7#64 = sp + 408#64 by rw [BitVec.add_assoc]; rfl] at hff_split; sep_rw [Entails.of_eq hff_split]
  demote_pts_n sp + 408#64, (leBytes64 0xffffffffffffffff#64).drop 7, 1, rfl; merge_u sp 408 1 7; sym_block to 0xfc
  rw [readSlice_byte_getD (by pm_omega : 31 < (xeddsaCapA sk).length), readSlice_32_lo 0 (by pm_omega), readSlice_32_hi 0 (by pm_omega),
      readSlice_32_lo 32 (by pm_omega), readSlice_32_hi 32 (by pm_omega), leBytes128_pair_of_len32 hcl_len]
  have hm_savedIV : (ptsTo sp .full (((sha512StateBytes sha512IV).drop 48).take 16 ++ ((sha512StateBytes sha512IV).drop 32).take 16) ∗
      ptsTo (sp + 32#64) .full (((sha512StateBytes sha512IV).drop 16).take 16 ++ ((sha512StateBytes sha512IV).drop 0).take 16)) = ptsTo sp .full xeddsaSavedIvBytes := by
    rw [ptsTo_merge_at sp .full _ _ 32 (by simp [hiv_len]) (by simp [hiv_len])]; unfold xeddsaSavedIvBytes; simp [List.append_assoc]
  have hm_iv0 : (ptsTo (sp + 512#64) .full (((sha512StateBytes sha512IV).drop 0).take 16 ++ ((sha512StateBytes sha512IV).drop 16).take 16) ∗
      ptsTo (sp + 544#64) .full (((sha512StateBytes sha512IV).drop 32).take 16 ++ ((sha512StateBytes sha512IV).drop 48).take 16)) = ptsTo (sp + 0x200#64) .full (sha512StateBytes sha512IV) := by
    rw [show sp + 544#64 = (sp + 512#64) + 32#64 by rw [BitVec.add_assoc]; rfl, ptsTo_merge_at (sp + 512#64) .full _ _ 32 (by simp [hiv_len]) (by simp [hiv_len])]
    have h1 : ((sha512StateBytes sha512IV).drop 0).take 16 ++ ((sha512StateBytes sha512IV).drop 16).take 16 = (sha512StateBytes sha512IV).take 32 := by
      have h := List.take_append_drop 16 ((sha512StateBytes sha512IV).take 32); rw [List.take_take, List.drop_take] at h; simpa using h
    have h2 : ((sha512StateBytes sha512IV).drop 32).take 16 ++ ((sha512StateBytes sha512IV).drop 48).take 16 = (sha512StateBytes sha512IV).drop 32 := by
      have h := List.take_append_drop 16 ((sha512StateBytes sha512IV).drop 32)
      rw [List.drop_drop, ← List.take_of_length_le (by simp [hiv_len] : ((sha512StateBytes sha512IV).drop 48).length ≤ 16)] at h; exact h
    rw [h1, h2, List.take_append_drop]
  have hm_pref_cl : (ptsTo (sp + 384#64) .full [0xfe#8] ∗ ptsTo (sp + 385#64) .full (leBytes64 0xffffffffffffffff#64) ∗
      ptsTo (sp + 393#64) .full (leBytes64 0xffffffffffffffff#64) ∗ ptsTo (sp + 401#64) .full ((leBytes64 0xffffffffffffffff#64).take 7) ∗
      ptsTo (sp + 408#64) .full (leBytes64 0xffffffffffffffff#64) ∗ ptsTo (sp + 416#64) .full (clampScalarBytes sk.bytes.toList)) =
      ptsTo (sp + 0x180#64) .full (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList) := by
    rw [show sp + 385#64 = (sp + 384#64) + 1#64 by rw [BitVec.add_assoc]; rfl, show sp + 393#64 = (sp + 384#64) + 9#64 by rw [BitVec.add_assoc]; rfl,
        show sp + 401#64 = (sp + 384#64) + 17#64 by rw [BitVec.add_assoc]; rfl, show sp + 408#64 = (sp + 384#64) + 24#64 by rw [BitVec.add_assoc]; rfl,
        show sp + 416#64 = (sp + 384#64) + 32#64 by rw [BitVec.add_assoc]; rfl, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
        ptsTo_merge_at (sp + 384#64) .full _ _ 1 rfl (by decide), ptsTo_merge_at (sp + 384#64) .full _ _ 9 (by decide) (by decide),
        ptsTo_merge_at (sp + 384#64) .full _ _ 17 (by decide) (by decide), ptsTo_merge_at (sp + 384#64) .full _ _ 24 (by decide) (by decide),
        xeddsaPrefixBytes_decomp, ptsTo_merge_at (sp + 384#64) .full _ _ 32 xeddsaPrefixBytes_length (by rw [hcl_len]; decide)]
  refine reaches_eq_frame hm_savedIV (by sep_perm) (reaches_eq_frame hm_iv0 (by sep_perm) (reaches_eq_frame hm_pref_cl (by sep_perm) ?_))
  sym_branch hbr_msg
  · have hmsg_ge64 : 64 ≤ msg.length := by rw [decide_eq_true_iff, BitVec.lt_def] at hbr_msg; simp at hbr_msg; pm_omega
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_ (xeddsa_msg_ge64_120_ok hpl hctx hhw_bit hhwcap hstack hsp h1328 hmsgLt hmsg_ge64 hmsgBnd (rb := rbCur) rfl rfl rfl rfl rfl rfl rfl rfl hsimd hcont)
    dsimp only [rbCur, sp, H1Outer, PrivateKeyAt]; exact Entails.trans (pure_sepConj_intro_left hprivBnd Entails.rfl) (Entails.of_eq (by sep_perm))
  · have hmsg_lt64 : msg.length < 64 := by rw [decide_eq_false_iff_not, BitVec.lt_def] at hbr_msg; simp at hbr_msg; pm_omega
    have hsplit_64 : ptsToUninit (sp + 0x1c0#64) 64 = (ptsToUninit (sp + 0x1c0#64) msg.length ∗ ptsToUninit ((sp + 0x180#64) + BitVec.ofNat 64 (64 + msg.length)) (127 - (64 + msg.length)) ∗ ptsToUninit (sp + 0x1ff#64) 1) := by
      rw [show ptsToUninit (sp + 0x1c0#64) 64 = ptsToUninit (sp + 0x1c0#64) (63 + 1) from rfl, ptsToUninit_add (by decide),
          show (sp + 0x1c0#64) + 63#64 = sp + 0x1ff#64 by rw [BitVec.add_assoc]; rfl, show (63 : Nat) = msg.length + (127 - (64 + msg.length)) by pm_omega,
          ptsToUninit_add (by pm_omega), show (sp + 0x1c0#64) + BitVec.ofNat 64 msg.length = (sp + 0x180#64) + BitVec.ofNat 64 (64 + msg.length) by
            rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 2; pm_omega, sepConj_assoc]
    sep_rw [Entails.of_eq hsplit_64]; sym_block to 0x10c
    have htoNat_msg : (BitVec.ofNat 64 msg.length).toNat = msg.length := by simp; pm_omega
    sep_rw [Entails.of_eq (show ptsToUninit (sp + 0x1c0#64) msg.length = ptsToUninit (sp + 0x1c0#64) (BitVec.ofNat 64 msg.length).toNat by rw [htoNat_msg])]
    have h1c0_bnd : (sp + 0x1c0#64).toNat + (BitVec.ofNat 64 msg.length).toNat ≤ 2 ^ 64 := by rw [htoNat_msg]; exact bv_off_bnd (off := 0x1c0#64) hsp_bnd (by change 448 + _ ≤ _; pm_omega)
    sym_call (memcpy_from_ctx hpl hctx dqMsg msg); have hsimd := step_simd hcs hsimd; sym_open_inv as ⟨_⟩
    sym_block to 0x11c; sym_step; rw [orr64_w32_of_lt64 hmsg_lt64, trunc8_ofNat64, and_ff_of_lt128 (by pm_omega)]
    have hm_preZ : (ptsTo (sp + 0x180#64) .full (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList) ∗ ptsTo (sp + 0x1c0#64) .full msg) =
        ptsTo (sp + 0x180#64) .full (xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg) := by
      rw [show sp + 0x1c0#64 = (sp + 0x180#64) + 64#64 by rw [BitVec.add_assoc]; rfl, ptsTo_merge_at (sp + 0x180#64) .full _ msg 64 (by simp [xeddsaPrefixBytes_length, hcl_len]) (by pm_omega)]
    refine reaches_eq_frame hm_preZ (by sep_perm) ?_
    set preZ := xeddsaPrefixBytes ++ clampScalarBytes sk.bytes.toList ++ msg
    have hpreZ_len : preZ.length = 64 + msg.length := by simp [preZ, xeddsaPrefixBytes_length, hcl_len]; pm_omega
    have hn0_0 : preZ.length / 128 = 0 := by pm_omega
    have hpos_eq : preZ.length % 128 = 64 + msg.length := by pm_omega
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_ (xeddsa_appendZ_overflow_1d0_ok hpl hctx hhw_bit hhwcap hstack hsp h1328 hmsgLt (by rw [hpos_eq]; pm_omega)
      (rb := rbCur) rfl rfl (by dsimp [rbCur]; rw [hpos_eq]) rfl rfl rfl rfl rfl rfl hsimd hcont)
    dsimp only [rbCur, sp, preZ, H1Outer, PrivateKeyAt] at *
    rw [hn0_0, hpos_eq, chunks128_zero, List.foldl_nil, Nat.mul_zero, List.drop_zero]
    exact Entails.trans (pure_sepConj_intro_left hprivBnd Entails.rfl) (Entails.of_eq (by sep_perm))

/-! ## 3. Hash 2 (`+0x028c → ret`) & XEdDSA Pure Algebraic Equivalence -/

section Hash2

attribute [local simp]
  encodeEd_len xeddsaCapA_length xeddsaSavedIvBytes_length
  AtomSep.Pure.leBytes64_length AtomSep.Pure.leBytes128_length

private theorem map_toBitVec_ofBitVec (xs : List (BitVec 8)) : (xs.map UInt8.ofBitVec).map UInt8.toBitVec = xs := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih]
private theorem u8Vec_map_ofBitVec {n : Nat} {bs : List (BitVec 8)} (h : bs.length = n) : (u8Vec n (bs.map UInt8.ofBitVec)).toList = bs := by
  unfold u8Vec; change List.take n ((bs.map UInt8.ofBitVec).map UInt8.toBitVec ++ List.replicate n 0#8) = bs
  rw [map_toBitVec_ofBitVec, List.take_append_of_le_length (by pm_omega), List.take_of_length_le (by pm_omega)]
private theorem edSmul_zero_any (P : VerifiedLibraries.Common.EdPoint) : edSmul 0 P = edZero := by
  have hloop : ∀ k Q acc, VerifiedLibraries.Common.edExtSmulLoop k 0 Q acc = acc := by intro k Q acc; cases k <;> rfl
  unfold edSmul; rw [hloop, edExtToAffine_edExtZero]
private theorem rev64_involutive_local (w : BitVec 64) : Arm64.rev64 (Arm64.rev64 w) = w := by
  unfold Arm64.rev64; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; interval_cases i <;> simp

private theorem sha512StateOf_sha512StateBytesBE_local (st : List.Vector (BitVec 64) 8) : sha512StateOf (sha512StateBytesBE st) = st := by
  have hbw (w : BitVec 64) : CryptoGames.XEdDSA.beWord 64 (toBEBytes 8 w) 0 = w := by
    rw [← leBytes64_rev64_eq_toBEBytes_8]; unfold CryptoGames.XEdDSA.beWord
    simp only [Nat.zero_mul, List.drop_zero, show (64 : Nat) / 8 = 8 from rfl, List.take_of_length_le (by simp : (Arm64.leBytes64 (Arm64.rev64 w)).length ≤ 8)]
    change CryptoGames.SHA512.beU64OfBytes (Arm64.leBytes64 (Arm64.rev64 w)) = w; rw [← rev64_eq_beU64_leBytes64, rev64_involutive_local]
  have hget : ∀ (l : List (BitVec 64)) (k : Nat) (hk : k < l.length), CryptoGames.XEdDSA.beWord 64 (l.flatMap (toBEBytes 8)) k = l[k] := by
    intro l; induction l with
    | nil => intro _ h; simp at h
    | cons w ws ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.flatMap_cons, List.getElem_cons_zero]
        have heq : ((toBEBytes 8 w ++ ws.flatMap (toBEBytes 8)).drop (0 * (64 / 8))).take (64 / 8) = toBEBytes 8 w := by simp [List.take_left' (toBEBytes_8_length w)]
        have h0 := hbw w; unfold CryptoGames.XEdDSA.beWord at h0 ⊢
        rw [heq]; rwa [Nat.zero_mul, List.drop_zero, show (64 : Nat) / 8 = 8 from rfl, List.take_of_length_le (by rw [toBEBytes_8_length])] at h0
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        have hdrop : (toBEBytes 8 w ++ ws.flatMap (toBEBytes 8)).drop ((k + 1) * (64 / 8)) = (ws.flatMap (toBEBytes 8)).drop (k * (64 / 8)) := by
          rw [show (k + 1) * (64 / 8) = (toBEBytes 8 w).length + k * (64 / 8) by rw [toBEBytes_8_length]; pm_omega, ← List.drop_drop, List.drop_left]
        unfold CryptoGames.XEdDSA.beWord; rw [hdrop]; exact ih k (by simp at hk; pm_omega)
  rcases st with ⟨l, hl⟩; apply List.Vector.eq; apply List.ext_getElem
  · simp [sha512StateOf, hl]
  · intro i hi₁ hi₂
    change (List.ofFn (fun j : Fin 8 => CryptoGames.XEdDSA.beWord 64 ((sha512StateBytesBE ⟨l, hl⟩).map UInt8.toBitVec) j.val))[i]'(by simp [hl] at hi₂ ⊢; pm_omega) = l[i]
    rw [List.getElem_ofFn]; unfold sha512StateBytesBE; rw [map_toBitVec_ofBitVec]; exact hget l i hi₂

private theorem sha512StateBytesBE_length_local (st : List.Vector (BitVec 64) 8) : (sha512StateBytesBE st).length = 64 := by
  rcases st with ⟨l, hl⟩
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hl; done)
  simp [sha512StateBytesBE, toBEBytes_8_length]

private theorem sha512Ref_realXeddsa_eq {data : List (BitVec 8)} (hbit : 8 * data.length < 2 ^ 64) :
    SignalPqxdh.sha512Ref realXeddsaPrimsBase (data.map UInt8.ofBitVec) = (sha512DigestBytes data).map UInt8.ofBitVec := by
  have hpad : SignalPqxdh.sha512Pad (data.map UInt8.ofBitVec) = (sha512PadBytes data).map UInt8.ofBitVec := by
    unfold SignalPqxdh.sha512Pad sha512PadBytes; rw [List.length_map]
    have hlo : SignalPqxdh.encodeBitLen64BE data.length = (toBEBytes 8 (BitVec.ofNat 64 (8 * data.length))).map UInt8.ofBitVec := by
      unfold SignalPqxdh.encodeBitLen64BE; rcases h : (data.length.toUInt64 * 8) with ⟨w⟩
      have hw : w = BitVec.ofNat 64 (8 * data.length) := by
        have hu := (congrArg UInt64.toBitVec h).symm; rw [UInt64.toBitVec_mul] at hu
        change w = BitVec.ofNat 64 data.length * BitVec.ofNat 64 8 at hu; rwa [← BitVec.ofNat_mul, Nat.mul_comm] at hu
      subst hw
      have hsh (v sv : BitVec 64) (s : Nat) (hsv : sv.toNat = s) (hs : s + 8 ≤ 64) :
          UInt8.ofBitVec ((v >>> sv &&& 0xFF#64).setWidth 8) = UInt8.ofBitVec (v.extractLsb' s 8) := by
        apply congrArg UInt8.ofBitVec; ext i hi; simp [hsv, show s + i < 64 by pm_omega, (by revert i hi; decide : (255#8)[i] = true)]
      change [UInt8.ofBitVec ((_ >>> 56#64 &&& 0xFF#64).setWidth 8), UInt8.ofBitVec ((_ >>> 48#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_ >>> 40#64 &&& 0xFF#64).setWidth 8), UInt8.ofBitVec ((_ >>> 32#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_ >>> 24#64 &&& 0xFF#64).setWidth 8), UInt8.ofBitVec ((_ >>> 16#64 &&& 0xFF#64).setWidth 8),
              UInt8.ofBitVec ((_ >>>  8#64 &&& 0xFF#64).setWidth 8), UInt8.ofBitVec ((_ &&& 0xFF#64).setWidth 8)] = _
      rw [hsh _ 56#64 56 rfl (by decide), hsh _ 48#64 48 rfl (by decide), hsh _ 40#64 40 rfl (by decide), hsh _ 32#64 32 rfl (by decide),
          hsh _ 24#64 24 rfl (by decide), hsh _ 16#64 16 rfl (by decide), hsh _ 8#64 8 rfl (by decide),
          show (BitVec.ofNat 64 (8 * data.length) &&& 0xFF#64).setWidth 8 = (BitVec.ofNat 64 (8 * data.length) >>> 0#64 &&& 0xFF#64).setWidth 8 by simp, hsh _ 0#64 0 rfl (by decide)]; rfl
    have hlen128 : SignalPqxdh.encodeBitLen128BE data.length = (sha512BitLen128BE data.length).map UInt8.ofBitVec := by
      unfold SignalPqxdh.encodeBitLen128BE sha512BitLen128BE; rw [Nat.div_eq_of_lt hbit, List.map_append, show (toBEBytes 8 0#64).map UInt8.ofBitVec = List.replicate 8 (0 : UInt8) from rfl, hlo]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate]; rw [hlen128]; rfl
  unfold SignalPqxdh.sha512Ref sha512DigestBytes; rw [hpad, show SignalPqxdh.sha512InitState = sha512StateBytesBE sha512IV by decide]
  set pad := sha512PadBytes data
  have hchunks : SignalPqxdh.chunkBlocks 128 (pad.map UInt8.ofBitVec) = (chunks128 (pad.length / 128) pad).map (List.map UInt8.ofBitVec) := by
    unfold SignalPqxdh.chunkBlocks chunks128; rw [List.length_map, List.map_map]; exact List.map_congr_left fun i _ => by simp [List.map_drop, List.map_take, Nat.mul_comm]
  dsimp only; rw [hchunks]
  have hfit64 : ∀ bs : List UInt8, bs.length = 64 → SignalPqxdh.fitBytesRef 64 bs = bs := fun bs h => by unfold SignalPqxdh.fitBytesRef; simp [h]
  have hfold : ∀ (blks : List (List (BitVec 8))) (st : List.Vector (BitVec 64) 8),
      (blks.map (List.map UInt8.ofBitVec)).foldl (SignalPqxdh.sha512Step realXeddsaPrimsBase) (sha512StateBytesBE st) = sha512StateBytesBE (blks.foldl sha512CompressState st) := by
    intro blks; induction blks with
    | nil => intro _; rfl
    | cons b bs ih =>
      intro st; simp only [List.map_cons, List.foldl_cons]
      have hstep : SignalPqxdh.sha512Step realXeddsaPrimsBase (sha512StateBytesBE st) (b.map UInt8.ofBitVec) = sha512StateBytesBE (sha512CompressState st b) := by
        unfold SignalPqxdh.sha512Step; rw [hfit64 _ (sha512StateBytesBE_length_local st)]
        change SignalPqxdh.fitBytesRef 64 (sha512StateBytesBE (sha512CompressState (sha512StateOf (sha512StateBytesBE st)) ((b.map UInt8.ofBitVec).map UInt8.toBitVec))) = _
        rw [sha512StateOf_sha512StateBytesBE_local, map_toBitVec_ofBitVec, hfit64 _ (sha512StateBytesBE_length_local _)]
      rw [hstep, ih]
  rw [hfold, hfit64 _ (sha512StateBytesBE_length_local _)]; rfl

private theorem realXeddsaSignVec_toList_eq (sk : PrivateKey) (msg tape : List (BitVec 8)) (hmsg_bit : 8 * (128 + msg.length) < 2 ^ 64) :
    let randVec : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
    let capA := xeddsaCapA sk; let r := xeddsaNonceR sk msg tape; let capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
    let h := natToLeBytes 32 (leBytesToNat (sha512DigestBytes (capR ++ capA ++ msg)) % edOrderL)
    let ha := natToLeBytes 32 ((leBytesToNat h * leBytesToNat (xeddsaScalarA sk)) % edOrderL)
    let s := natToLeBytes 32 ((leBytesToNat ha + leBytesToNat r) % edOrderL)
    capR ++ s.take 31 ++ [(s.getD 31 0#8 &&& 0x7f#8) ||| (capA.getD 31 0#8 &&& 0x80#8)] = (realXeddsaSignVec sk.bytes msg randVec).toList := by
  dsimp only; set rand64 := (coinsDraw tape 64).1; have hrand64 : rand64.length = 64 := coinsDraw_fst_length tape 64
  set clSk := clampScalarBytes sk.bytes.toList; have hclSk : clSk.length = 32 := (clampScalarBytes_props sk.bytes.toList_length).1
  set a := xeddsaScalarA sk; set capA := xeddsaCapA sk; set r := xeddsaNonceR sk msg tape; set capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
  set h := natToLeBytes 32 (leBytesToNat (sha512DigestBytes (capR ++ capA ++ msg)) % edOrderL)
  set ha := natToLeBytes 32 ((leBytesToNat h * leBytesToNat a) % edOrderL); set s := natToLeBytes 32 ((leBytesToNat ha + leBytesToNat r) % edOrderL)
  have hh_len : h.length = 32 := by unfold h; simp [natToLeBytes]
  have hha_len : ha.length = 32 := by unfold ha; simp [natToLeBytes]
  have hs_len : s.length = 32 := by unfold s; simp [natToLeBytes]
  have hsig_len : (capR ++ s.take 31 ++ [(s.getD 31 0#8 &&& 0x7f#8) ||| (capA.getD 31 0#8 &&& 0x80#8)]).length = 64 := by simp [capR, hs_len]
  have hedBaseMul (x : List (BitVec 8)) (hx_len : x.length = 32) (hx_lt : leBytesToNat x < edOrderL) edD :
      realXeddsaPrims.doubleScalarMulBasepoint (List.replicate 32 (0 : UInt8)) edD (x.map UInt8.ofBitVec) = edSmul (leBytesToNat x) edBasepoint := by
    change edAdd (edSmul (leBytesToNat (u8Vec 32 (List.replicate 32 (0 : UInt8))).toList) edD) (edSmul (leBytesToNat (u8Vec 32 (x.map UInt8.ofBitVec)).toList) edBasepoint) = _
    rw [show leBytesToNat (u8Vec 32 (List.replicate 32 (0 : UInt8))).toList = 0 by decide, edSmul_zero_any, u8Vec_map_ofBitVec hx_len,
        edZero_edAdd (edOnCurve_edSmul (lt_trans (lt_trans hx_lt edOrderL_lt_two_pow_255) (by decide)) edOnCurve_edBasepoint)]
  have hreal_eq : realXeddsaSign (sk.bytes.toList.map UInt8.ofBitVec) (msg.map UInt8.ofBitVec) (rand64.map UInt8.ofBitVec) =
      (capR ++ s.take 31 ++ [(s.getD 31 0#8 &&& 0x7f#8) ||| (capA.getD 31 0#8 &&& 0x80#8)]).map UInt8.ofBitVec := by
    unfold realXeddsaSign; dsimp only
    have hkeyData : SignalPqxdh.clampScalar25519 (sk.bytes.toList.map UInt8.ofBitVec) = clSk.map UInt8.ofBitVec := (clampScalarBytes_map_ofBitVec_eq_signalPqxdh sk.bytes.toList_length).symm
    have hfitRand : SignalPqxdh.fitBytesRef 64 (rand64.map UInt8.ofBitVec) = rand64.map UInt8.ofBitVec := by unfold SignalPqxdh.fitBytesRef; simp [hrand64]
    have ha_eq : realXeddsaPrims.scalarFromBytesModOrder (clSk.map UInt8.ofBitVec) = a.map UInt8.ofBitVec := by
      change (natToLeBytes 32 (leBytesToNat (u8Vec 32 (clSk.map UInt8.ofBitVec)).toList % edOrderL)).map UInt8.ofBitVec = _; rw [u8Vec_map_ofBitVec hclSk]; rfl
    have hr_eq : realXeddsaPrims.scalarFromWide (realXeddsaPrims.sha512 (([0xFE] ++ List.replicate 31 (0xFF : UInt8)) ++ clSk.map UInt8.ofBitVec ++ msg.map UInt8.ofBitVec ++ rand64.map UInt8.ofBitVec)) = r.map UInt8.ofBitVec := by
      rw [show ([0xFE] ++ List.replicate 31 (0xFF : UInt8)) = xeddsaPrefixBytes.map UInt8.ofBitVec by decide, ← List.map_append, ← List.map_append, ← List.map_append]
      change (natToLeBytes 32 (leBytesToNat (u8Vec 64 (SignalPqxdh.sha512Ref realXeddsaPrimsBase ((xeddsaPrefixBytes ++ clSk ++ msg ++ rand64).map UInt8.ofBitVec))).toList % edOrderL)).map UInt8.ofBitVec = _
      have hd1 : (xeddsaPrefixBytes ++ clSk ++ msg ++ rand64).length = 128 + msg.length := by simp [xeddsaPrefixBytes_length, hclSk, hrand64]; pm_omega
      rw [sha512Ref_realXeddsa_eq (by rw [hd1]; exact hmsg_bit), u8Vec_map_ofBitVec (sha512DigestBytes_length _)]; rfl
    have hh_eq : realXeddsaPrims.scalarFromWide (realXeddsaPrims.sha512 (capR.map UInt8.ofBitVec ++ capA.map UInt8.ofBitVec ++ msg.map UInt8.ofBitVec)) = h.map UInt8.ofBitVec := by
      rw [← List.map_append, ← List.map_append]
      change (natToLeBytes 32 (leBytesToNat (u8Vec 64 (SignalPqxdh.sha512Ref realXeddsaPrimsBase ((capR ++ capA ++ msg).map UInt8.ofBitVec))).toList % edOrderL)).map UInt8.ofBitVec = _
      rw [sha512Ref_realXeddsa_eq (by simp [capR, capA]; pm_omega), u8Vec_map_ofBitVec (sha512DigestBytes_length _)]
    have hha_eq : realXeddsaPrims.scalarMul (h.map UInt8.ofBitVec) (a.map UInt8.ofBitVec) = ha.map UInt8.ofBitVec := by
      change (natToLeBytes 32 ((leBytesToNat (u8Vec 32 (h.map UInt8.ofBitVec)).toList * leBytesToNat (u8Vec 32 (a.map UInt8.ofBitVec)).toList) % edOrderL)).map UInt8.ofBitVec = _
      rw [u8Vec_map_ofBitVec hh_len, u8Vec_map_ofBitVec (xeddsaScalarA_length sk)]
    have hs_eq : realXeddsaPrims.scalarAdd (ha.map UInt8.ofBitVec) (r.map UInt8.ofBitVec) = s.map UInt8.ofBitVec := by
      change (natToLeBytes 32 ((leBytesToNat (u8Vec 32 (ha.map UInt8.ofBitVec)).toList + leBytesToNat (u8Vec 32 (r.map UInt8.ofBitVec)).toList) % edOrderL)).map UInt8.ofBitVec = _
      rw [u8Vec_map_ofBitVec hha_len, u8Vec_map_ofBitVec (xeddsaNonceR_length sk msg tape)]
    have hcapA_eq : ∀ edD, realXeddsaPrims.compress (realXeddsaPrims.doubleScalarMulBasepoint (List.replicate 32 0) edD (a.map UInt8.ofBitVec)) = capA.map UInt8.ofBitVec :=
      fun edD => by rw [hedBaseMul a (xeddsaScalarA_length sk) (leBytesToNat_xeddsaScalarA_lt sk) edD]; rfl
    have hcapR_eq : ∀ edD, realXeddsaPrims.compress (realXeddsaPrims.doubleScalarMulBasepoint (List.replicate 32 0) edD (r.map UInt8.ofBitVec)) = capR.map UInt8.ofBitVec :=
      fun edD => by rw [hedBaseMul r (xeddsaNonceR_length sk msg tape) (leBytesToNat_xeddsaNonceR_lt sk msg tape) edD]; rfl
    rw [hkeyData, hfitRand, ha_eq, hcapA_eq, hr_eq, hcapR_eq, hh_eq, hha_eq, hs_eq]
    have hget31 (xs : List (BitVec 8)) (hxs : xs.length = 32) : (xs.map UInt8.ofBitVec).getD 31 0 = UInt8.ofBitVec (xs.getD 31 0#8) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hxs] : 31 < (xs.map UInt8.ofBitVec).length), List.getElem?_eq_getElem (by pm_omega : 31 < xs.length)]
    rw [hget31 s hs_len, hget31 capA (xeddsaCapA_length sk)]; simp only [List.map_append, List.map_take, List.map_cons, List.map_nil]; rfl
  change _ = (u8Vec 64 (realXeddsaSign (sk.bytes.toList.map UInt8.ofBitVec) (msg.map UInt8.ofBitVec) (rand64.map UInt8.ofBitVec))).toList
  rw [hreal_eq, u8Vec_map_ofBitVec hsig_len]

private theorem bfxil_sign_bit_eq (a31 s31 : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 a31 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1) ||| BitVec.zeroExtend 64 s31 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1)))) =
      (s31 &&& 0x7f#8) ||| (a31 &&& 0x80#8) := by
  rw [show BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1) = 0x7f#64 from rfl]; apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> simp
private theorem orr_w20_64_eq {n : Nat} (hn : n < 64) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) ||| 274877907008#64))) = BitVec.ofNat 8 (64 + n) :=
  (by decide : ∀ k : Fin 64, BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val)) ||| 274877907008#64))) = BitVec.ofNat 8 (64 + k.val)) ⟨n, hn⟩
private theorem xeddsaSavedIvBytes_restore :
    (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xeddsaSavedIvBytes 32 32) 16) ++ leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xeddsaSavedIvBytes 32 32) 0)) ++
    (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xeddsaSavedIvBytes 0 32) 16) ++ leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xeddsaSavedIvBytes 0 32) 0)) = sha512StateBytes sha512IV := by decide
private theorem bp_table_page_add (addr : BitVec 64) : (addr &&& 0xfffffffffffff000#64) + AndOp.and addr 0xfff#64 = addr := by
  have hand : (addr &&& 0xfffffffffffff000#64) &&& (addr &&& 0xfff#64) = 0#64 := by apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> simp
  change (addr &&& 0xfffffffffffff000#64) + (addr &&& 0xfff#64) = addr; rw [BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> simp
private theorem merge_buf128_copy_h2 (dst : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 128) :
    (ptsTo dst .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 32) 0) ++ leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 32) 16)) ∗
     ptsTo (dst + 0x20#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 32 32) 0) ++ leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 32 32) 16)) ∗
     ptsTo (dst + 0x40#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 64 32) 0) ++ leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 64 32) 16)) ∗
     ptsTo (dst + 0x60#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 96 32) 0) ++ leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 96 32) 16))) = ptsTo dst .full bs := by
  rw [readSlice_pair32 0 (by pm_omega), readSlice_pair32 32 (by pm_omega), readSlice_pair32 64 (by pm_omega), readSlice_pair32 96 (by pm_omega),
      ← sepConj_assoc, ← sepConj_assoc, ptsTo_merge_at dst .full _ _ 32 (by simp [hlen]) (by simp [hlen]),
      ptsTo_merge_at dst .full _ _ 64 (by simp [hlen]) (by simp [hlen]), ptsTo_merge_at dst .full _ _ 96 (by simp [hlen]) (by simp [hlen])]
  have h1 : (bs.drop 0).take 32 ++ (bs.drop 32).take 32 = bs.take 64 := by have h := List.take_append_drop 32 (bs.take 64); rw [List.take_take, List.drop_take] at h; simpa using h
  have h2 : bs.take 64 ++ (bs.drop 64).take 32 = bs.take 96 := by have h := List.take_append_drop 64 (bs.take 96); rw [List.take_take, List.drop_take] at h; exact h
  rw [h1, h2, List.take_of_length_le (by simp [hlen] : (bs.drop 96).length ≤ 32), List.take_append_drop]
private theorem take15_append_drop15_take16 {s : List (BitVec 8)} : s.take 15 ++ (s.drop 15).take 16 = s.take 31 := by
  have h := List.take_append_drop 15 (s.take 31); rw [List.take_take, List.drop_take] at h; simpa using h
private theorem reaches_msg_bit {onExit : ProcessOutcome → Prop} {pc msgPtr : BitVec 64} {dqMsg : Dfrac} {msg : List (BitVec 8)} {Cur Rest : SepProp} {post : BitVec 64 → SepProp}
    (heq : Cur = (ptsTo msgPtr dqMsg msg ∗ Rest)) (h : 8 * (128 + msg.length) < 2 ^ 64 → Reaches onExit pc Cur post) : Reaches onExit pc Cur post := by
  by_cases hnil : msg = []
  · exact h (by simp [hnil])
  · rw [heq]; refine Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _) (ptsTo_va_bound hnil)) fun hva => ?_; rw [← heq]; exact h (by unfold USER_VA_LIMIT at hva; pm_omega)
private theorem ptsTo_s16_overlap_split (p : BitVec 64) {s : List (BitVec 8)} (hs : s.length = 32) :
    ptsTo p .full (s.take 16) = (ptsTo p .full (s.take 15) ∗ ptsTo (p + 15#64) .full ((s.take 16).drop 15)) := by
  have htd := (List.take_append_drop 15 (s.take 16)).symm; rw [List.take_take, show min 15 16 = 15 from rfl] at htd
  conv_lhs => rw [htd]
  rw [ptsTo_append (by simp [hs]), show (s.take 15).length = 15 by simp [hs]]

private abbrev H2Post (γ : GName) (pl : LinkPlacement) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (dqSk dqMsg dqTape : Dfrac) (outResultPtr privKeyPtr msgPtr coinsPtr nextPtr : BitVec 64)
    (sk : PrivateKey) (msg tape : List (BitVec 8)) (stackNeed : Nat) (rb0 : MachineRegs) (ctx R : SepProp) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ (sepExists fun rb' : MachineRegs =>
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ ctx ∗ regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
    (xeddsaSignMultipartSpec γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
      dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape stackNeed).post rb0 rb' ∗ R)

private abbrev H2Outer (γ : GName) (pl : LinkPlacement) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (dqSk dqMsg dqTape : Dfrac) (outResultPtr privKeyPtr msgPtr nextPtr : BitVec 64) (sk : PrivateKey) (msg tape : List (BitVec 8)) (rb0 : MachineRegs) (R : SepProp) : SepProp :=
  let sp := rb0.sp - 0x530#64; let nowLen := min tape.length 64
  ptsToUninit sp 0x040 ∗ ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗ xeddsaSaveArea rb0.sp rb0 ∗
  ptsToUninit outResultPtr 24 ∗ PrivateKeyAt privKeyPtr dqSk sk ∗ ptsTo msgPtr dqMsg msg ∗
  ptsTo nextPtr dqTape (tape.take nowLen) ∗ CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗ Sha512HwStorageInv pl ∗
  DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64) ∗ R

section H2Conts

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (hpl : KeygenCryptoPlacement pl) (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
  (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
  (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) (hpool : ctx ⊢ deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
  {γ : GName} {gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat} {dqSk dqMsg dqTape : Dfrac}
  {outResultPtr privKeyPtr msgPtr coinsPtr nextPtr : BitVec 64} {sk : PrivateKey} {msg tape : List (BitVec 8)} {stackNeed : Nat}
  {rb0 rb : MachineRegs} {R : SepProp}
  (hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0) (h1328 : 0x530 ≤ rb0.sp.toNat)
  (houtBnd : outResultPtr.toNat + 24 ≤ 2 ^ 64) (hmsg_bit : 8 * (128 + msg.length) < 2 ^ 64)

include hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte hctx hpool hstack hsp h1328 houtBnd hmsg_bit

set_option maxHeartbeats 400000 in
private theorem xeddsa_pack_epilogue_3f4_ok
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = (rb0.sp - 0x530#64) + 0x4d0#64)
    (hx19 : rb.x19 = outResultPtr) (hx22 : rb.x22 = (rb0.sp - 0x530#64) + 0x450#64) (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64) (hsimd : Simd8Eq rb rb0) :
    let sp := rb0.sp - 0x530#64; let r := xeddsaNonceR sk msg tape; let capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
    let h := natToLeBytes 32 (leBytesToNat (sha512DigestBytes (capR ++ xeddsaCapA sk ++ msg)) % edOrderL)
    let ha := natToLeBytes 32 ((leBytesToNat h * leBytesToNat (xeddsaScalarA sk)) % edOrderL)
    let s := natToLeBytes 32 ((leBytesToNat ha + leBytesToNat r) % edOrderL)
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x3f4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗ ptsToUninit (sp + 0x060#64) 0x210 ∗ ptsTo (sp + 0x270#64) .full capR ∗
       ptsToUninit (sp + 0x290#64) 0x1c0 ∗ ptsTo (sp + 0x450#64) .full s ∗ ptsToUninit (sp + 0x470#64) 0x060 ∗
       H2Outer γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr nextPtr sk msg tape rb0 R)
      (H2Post γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape stackNeed rb0 ctx R) := by
  dsimp only [H2Outer, H2Post]; have hcode := ctx_code_xeddsa hctx
  have v410 := hpl.ven_xeddsa_none (off := 0x0410); have v41c := hpl.ven_xeddsa_none (off := 0x041c); have v454 := hpl.ven_xeddsa_none (off := 0x0454)
  have hsp_lt := rb0.sp.isLt; set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := sp530_bnd h1328
  have hsp_al16 : sp.toNat % 16 = 0 := sp530_al16 hsp h1328
  have hcl_len : (clampScalarBytes sk.bytes.toList).length = 32 := (clampScalarBytes_props sk.bytes.toList_length).1
  set r := xeddsaNonceR sk msg tape; set capR := encodeEd (edSmul (leBytesToNat r) edBasepoint); have hcapR_len : capR.length = 32 := encodeEd_len _
  set h := natToLeBytes 32 (leBytesToNat (sha512DigestBytes (capR ++ xeddsaCapA sk ++ msg)) % edOrderL)
  set ha := natToLeBytes 32 ((leBytesToNat h * leBytesToNat (xeddsaScalarA sk)) % edOrderL)
  set s := natToLeBytes 32 ((leBytesToNat ha + leBytesToNat r) % edOrderL); have hs_len : s.length = 32 := by unfold s; simp [natToLeBytes]
  have hrb : { rb with sp := sp, x29 := sp + 0x4d0#64, x19 := outResultPtr, x22 := sp + 0x450#64, x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64 } = rb := by
    dsimp only [sp] at hsp_rb hfp_rb hx22 ⊢; rw [← hfp_rb, ← hx22, ← hsp_rb, ← hx19, ← hx23]
  rw [← hrb]
  have h470_segs := ptsToUninit_eq_segments [32, 32, 16, 15, 1] (sp + 0x470#64) (by decide)
  simp only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at h470_segs; sep_rw [Entails.of_eq h470_segs]
  sym_block to 0x40c; rw [leBytes128_pair32 hcapR_len, readSlice_16 0 (by pm_omega), List.drop_zero]
  have hsp4b := ptsTo_s16_overlap_split (sp + 0x4b0#64) hs_len
  rw [show (sp + 0x4b0#64) + 15#64 = sp + 0x4bf#64 by rw [BitVec.add_assoc]; rfl] at hsp4b; refine reaches_eq_frame hsp4b (by sep_perm) ?_
  demote_pts_n sp + 0x4bf#64, (s.take 16).drop 15, 1, (by simp [hs_len])
  have hm4bf := (ptsToUninit_add (addr := sp + 0x4bf#64) (m := 1) (n := 15) (by decide)).symm
  rw [show (sp + 0x4bf#64) + 1#64 = sp + 0x4c0#64 by rw [BitVec.add_assoc]; rfl] at hm4bf; refine reaches_eq_frame hm4bf (by sep_perm) ?_
  sym_block to 0x410; rw [readSlice_16 15 (by pm_omega)]
  have hm_s31 : (ptsTo (sp + 0x4b0#64) .full (s.take 15) ∗ ptsTo (sp + 0x4bf#64) .full ((s.drop 15).take 16)) = ptsTo (sp + 0x4b0#64) .full (s.take 31) := by
    rw [show sp + 0x4bf#64 = (sp + 0x4b0#64) + 15#64 by rw [BitVec.add_assoc]; rfl, ptsTo_merge_at (sp + 0x4b0#64) .full _ _ 15 (by simp [hs_len]) (by simp [hs_len]), take15_append_drop15_take16]
  refine reaches_eq_frame hm_s31 (by sep_perm) ?_
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime (ctx_runtime hctx)); have hsimd := step_simd hcs hsimd; sym_block to 0x41c
  sym_call (rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hpl.runtime (ctx_runtime hctx) hpool gid0 ma0 m0 paFloor saFloor 64 (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64))
  have hsimd := step_simd hcs hsimd; sym_open_inv as ⟨hbuf_ne, hbuf_al16, hbuf_va, hbuf_bnd⟩
  sym_bind_regs rbAlloc; set bufPtr := rbAlloc.x0; rw [Nat.add_sub_cancel, Nat.add_sub_cancel]; sym_branch hbr_oom
  · exfalso; exact hbuf_ne (beq_iff_eq.mp hbr_oom)
  · sep_rw [Entails.of_eq (ptsToUninit_add (addr := outResultPtr) (m := 8) (n := 16) (by decide))]
    have hbuf_segs := ptsToUninit_eq_segments [32, 16, 15, 1] bufPtr (by decide)
    simp only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at hbuf_segs; sep_rw [Entails.of_eq hbuf_segs]
    sym_block to 0x448; rw [leBytes128_pair32 hcapR_len, readSlice_16 0 (by simp [hs_len]), List.drop_zero, List.take_take, show min 16 31 = 16 from rfl]
    have hsp_b := ptsTo_s16_overlap_split (bufPtr + 32#64) hs_len
    rw [show (bufPtr + 32#64) + 15#64 = bufPtr + 47#64 by rw [BitVec.add_assoc]; rfl] at hsp_b; refine reaches_eq_frame hsp_b (by sep_perm) ?_
    demote_pts_n bufPtr + 47#64, (s.take 16).drop 15, 1, (by simp [hs_len])
    have hmb47 := (ptsToUninit_add (addr := bufPtr + 47#64) (m := 1) (n := 15) (by decide)).symm
    rw [show (bufPtr + 47#64) + 1#64 = bufPtr + 48#64 by rw [BitVec.add_assoc]; rfl] at hmb47; refine reaches_eq_frame hmb47 (by sep_perm) ?_
    sym_block to 0x454
    sym_call ((curve25519_holds hpl.curve25519).x25519_static_drop_ok 0 (sp + 0x40#64) (clampScalarBytes sk.bytes.toList) (ctx_curve25519 hctx))
    have hsimd := step_simd hcs hsimd; refine reaches_eq_frame (xeddsaSaveArea_eq_sp (sp0 := rb0.sp) (rb0 := rb0)) (by sep_perm) ?_; sym_block to 0x474
    have hsig_buf : (ptsTo bufPtr .full capR ∗ ptsTo (bufPtr + 32#64) .full (s.take 15) ∗
        ptsTo (bufPtr + 47#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice (s.take 31) 15 16) 0)) ∗
        ptsTo (bufPtr + 63#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 ((xeddsaCapA sk).getD 31 0#8) &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1) |||
           BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice s 31 1).getD 0 0#8) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 7 - 1))))]) =
        ptsTo bufPtr .full (realXeddsaSignVec sk.bytes msg ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩).toList := by
      rw [readSlice_16 15 (by simp [hs_len]), List.drop_take, show 31 - 15 = 16 from rfl, List.take_take, show min 16 16 = 16 from rfl,
          readSlice_byte_getD (by pm_omega : 31 < s.length), bfxil_sign_bit_eq, ← sepConj_assoc, ← sepConj_assoc,
          ptsTo_merge_at bufPtr .full capR (s.take 15) 32 hcapR_len (by simp [hs_len]),
          ptsTo_merge_at bufPtr .full (capR ++ s.take 15) ((s.drop 15).take 16) 47 (by simp [hcapR_len, hs_len]) (by simp [hs_len]),
          ptsTo_merge_at bufPtr .full _ _ 63 (by simp [hcapR_len, hs_len]) (by simp), List.append_assoc capR (s.take 15), take15_append_drop15_take16, realXeddsaSignVec_toList_eq sk msg tape hmsg_bit]
    refine reaches_eq_frame hsig_buf (by sep_perm) ?_
    demote_pts sp + 0x270#64, capR, hcapR_len; demote_pts sp + 0x450#64, s, hs_len
    demote_pts sp + 0x490#64, capR, hcapR_len; demote_pts_n sp + 0x4b0#64, s.take 31, 31, (by simp [hs_len])
    stack_frame join sp; sym_stack_free; rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) = 64#64 from rfl]
    refine reaches_eq_frame (ptsTo_merge_cnt16 (outResultPtr + 8#64) bufPtr 64#64).symm (by sep_perm) ?_
    have hbox : (ptsToU64 (outResultPtr + 8#64) .full bufPtr ∗ ptsToU64 ((outResultPtr + 8#64) + 8#64) .full 64#64 ∗
        ptsTo bufPtr .full (realXeddsaSignVec sk.bytes msg ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩).toList ∗ MallocngBlock γ bufPtr 64) ⊢
        RustBoxSliceOwn (MallocngBlock γ) (outResultPtr + 8#64) .full (realXeddsaSignVec sk.bytes msg ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩).toList := by
      unfold RustBoxSliceOwn; refine Entails.trans ?_ (sepExists_intro _ bufPtr); rw [List.Vector.toList_length]
      refine pure_sepConj_intro_left ⟨bv_off_bnd houtBnd (by decide), by decide, hbuf_ne, by pm_omega⟩ ?_; simp only [show ¬(64 = 0) by decide, ↓reduceIte]; sep_perm
    sep_rw [hbox]; rw [show sp + 0x530#64 = rb0.sp by exact BitVec.sub_add_cancel rb0.sp 0x530#64]; sym_step; sym_bind_regs rbFinal
    refine Reaches.mono_pre ?_ (Reaches.refl_post onExit rb0.x30 _)
    refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rbFinal))
    refine pure_sepConj_intro_left (csp_of_keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd) ?_
    dsimp only [xeddsaSignMultipartSpec]; rw [show ptsTo outResultPtr .full (leBytes64 0#64) = ptsToU64 outResultPtr .full 0#64 from rfl]; sep_perm

variable {hwcapVal : BitVec 64} (hhw_bit : (hwcapVal &&& 2228224#64) ≠ 0#64)
  (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCalleeSpec hwcapVal 32 emp emp))
include hhw_bit hhwcap

set_option maxHeartbeats 400000 in
private theorem xeddsa_finalize_378_ok
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = outResultPtr) (hx22 : rb.x22 = rb0.sp - 0xe0#64) (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64) (hsimd : Simd8Eq rb rb0) :
    let sp := rb0.sp - 0x530#64; let r := xeddsaNonceR sk msg tape; let capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
    let fullData := capR ++ xeddsaCapA sk ++ msg; let blockLen := fullData.length / 128; let rem := fullData.drop (128 * blockLen)
    let st := (chunks128 blockLen (fullData.take (128 * blockLen))).foldl sha512CompressState sha512IV
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x378#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗ ptsToUninit (sp + 0x060#64) 0x040 ∗ ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
       ptsToUninit (sp + 0x0c0#64) 0x190 ∗ ptsTo (sp + 0x250#64) .full r ∗ ptsTo (sp + 0x270#64) .full capR ∗ ptsTo (sp + 0x290#64) .full rem ∗
       ptsToUninit ((sp + 0x290#64) + BitVec.ofNat 64 rem.length) (127 - rem.length) ∗ ptsTo (sp + 0x30f#64) .full [BitVec.ofNat 8 rem.length] ∗
       ptsTo (sp + 0x310#64) .full (sha512StateBytes st) ∗ ptsTo (sp + 0x350#64) .full (leBytes64 (BitVec.ofNat 64 blockLen) ++ leBytes64 0#64) ∗
       ptsToUninit (sp + 0x360#64) 0x170 ∗ H2Outer γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr nextPtr sk msg tape rb0 R)
      (H2Post γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape stackNeed rb0 ctx R) := by
  dsimp only [H2Outer]; have hcode := ctx_code_xeddsa hctx
  have v3c0 := hpl.ven_xeddsa_none (off := 0x03c0); have v3d8 := hpl.ven_xeddsa_none (off := 0x03d8); have v3f0 := hpl.ven_xeddsa_none (off := 0x03f0)
  have hsp_lt := rb0.sp.isLt; set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := sp530_bnd h1328
  have hsp_al16 : sp.toNat % 16 = 0 := sp530_al16 hsp h1328
  have ha_len := xeddsaScalarA_length sk; have ha_lt := leBytesToNat_xeddsaScalarA_lt sk
  set r := xeddsaNonceR sk msg tape; have hr_len : r.length = 32 := xeddsaNonceR_length sk msg tape; have hr_lt := leBytesToNat_xeddsaNonceR_lt sk msg tape
  set capR := encodeEd (edSmul (leBytesToNat r) edBasepoint); have hcapR_len : capR.length = 32 := encodeEd_len _
  set fullData := capR ++ xeddsaCapA sk ++ msg; have hfd_len : fullData.length = 64 + msg.length := by simp [fullData]; pm_omega
  set blockLen := fullData.length / 128; set rem := fullData.drop (128 * blockLen)
  set st := (chunks128 blockLen (fullData.take (128 * blockLen))).foldl sha512CompressState sha512IV
  have hst_len : (sha512StateBytes st).length = 64 := sha512StateBytes_length st; have hrem_lt : rem.length < 128 := by simp [rem, blockLen]; pm_omega
  have hrb : { rb with sp := sp, x29 := sp + 0x4d0#64, x19 := outResultPtr, x22 := sp + 0x450#64, x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64 } = rb := by
    rw [show sp + 0x4d0#64 = rb0.sp - 0x60#64 by dsimp [sp]; pm_bv_omega, show sp + 0x450#64 = rb0.sp - 0xe0#64 by dsimp [sp]; pm_bv_omega]
    dsimp only [sp] at hsp_rb ⊢; rw [← hsp_rb, ← hfp_rb, ← hx19, ← hx22, ← hx23]
  rw [← hrb]; refine reaches_materialize_frame ((sp + 0x290#64) + BitVec.ofNat 64 rem.length) (127 - rem.length) (by sep_perm) fun bufPad hpad_len => ?_
  set buf128 := rem ++ bufPad ++ [BitVec.ofNat 8 rem.length]; have hbuf128 : buf128.length = 128 := by simp [buf128, hpad_len]; pm_omega
  have hm_buf := ptsTo_buf128_eq (sp + 0x290#64) hpad_len hrem_lt
  rw [show (sp + 0x290#64) + 0x7f#64 = sp + 0x30f#64 by rw [BitVec.add_assoc]; rfl] at hm_buf; refine reaches_eq_frame hm_buf (by sep_perm) ?_
  have h360_segs := ptsToUninit_eq_segments [32, 32, 32, 32, 32, 16, 16, 16, 16, 16, 128] (sp + 0x360#64) (by decide)
  simp only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at h360_segs; sep_rw [Entails.of_eq h360_segs]; sym_block to 0x3c0
  have ha : sp + 0x3a0#64 = (sp + 0x380#64) + 0x20#64 ∧ sp + 0x3c0#64 = (sp + 0x380#64) + 0x40#64 ∧ sp + 0x3e0#64 = (sp + 0x380#64) + 0x60#64 ∧
      sp + 0x410#64 = (sp + 0x400#64) + 0x10#64 ∧ sp + 0x420#64 = (sp + 0x400#64) + 0x20#64 ∧ sp + 0x430#64 = (sp + 0x400#64) + 0x30#64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> pm_bv_omega
  rw [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2]
  refine reaches_eq_frame (merge_buf128_copy_h2 (sp + 0x380#64) hbuf128) (by sep_perm) ?_
  refine reaches_eq_frame (merge_st64_copy (sp + 0x400#64) (sha512StateBytes_length st)) (by sep_perm) ?_
  refine reaches_bupd_frame (sha512_hasher_pack_380 sp (st := st) (blockLen := blockLen) (sp530_off_bnd_bv hsp_bnd (by decide)) hrem_lt hpad_len (by pm_omega)) (by sep_perm) ?_
  sym_call (scalar_from_hash_sha512_atom_ok hpl (sp + 0x360#64) (sp + 0x380#64) rem st blockLen (stackNeed := 4608) (by decide) hctx hhw_bit hhwcap)
  have hsimd := step_simd hcs hsimd; rw [scalarFromSha512State_stream_eq fullData]
  set h := natToLeBytes 32 (leBytesToNat (sha512DigestBytes fullData) % edOrderL)
  have hh_len : h.length = 32 := by unfold h; simp [natToLeBytes]
  have hh_lt : leBytesToNat h < edOrderL := natToLeBytes_mod_edOrderL_lt _
  demote_pts sp + 0x290#64, buf128, hbuf128; demote_pts sp + 0x310#64, sha512StateBytes st, sha512StateBytes_length st
  demote_pts_n sp + 0x350#64, leBytes64 (BitVec.ofNat 64 blockLen) ++ leBytes64 0#64, 16, rfl
  split_uninit sp 896 32 176; split_uninit sp 1104 32 96; split_uninit sp 1136 32 64; sym_block to 0x3d8
  have hfp_sub60 : (sp + 0x4d0#64) - 0x60#64 = sp + 0x470#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  rw [leBytes128_pair32 ha_len, hfp_sub60]
  sym_call ((curve25519_holds hpl.curve25519).scalar_val_mul_ok (sp + 0x360#64) (sp + 0x380#64) (sp + 0x470#64) .full .full h (xeddsaScalarA sk) (ctx_curve25519 hctx))
  have hsimd := step_simd hcs hsimd; set ha := natToLeBytes 32 ((leBytesToNat h * leBytesToNat (xeddsaScalarA sk)) % edOrderL)
  have hha_len : ha.length = 32 := by unfold ha; simp [natToLeBytes]
  have hha_lt : leBytesToNat ha < edOrderL := natToLeBytes_mod_edOrderL_lt _
  demote_pts sp + 0x380#64, xeddsaScalarA sk, ha_len; sym_block to 0x3f0
  rw [leBytes128_pair32 hr_len, show (sp + 0x4d0#64) - 0x80#64 = sp + 0x450#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl, hfp_sub60]
  sym_call ((curve25519_holds hpl.curve25519).scalar_val_add_ok (sp + 0x470#64) (sp + 0x380#64) (sp + 0x450#64) .full .full ha r (ctx_curve25519 hctx))
  have hsimd := step_simd hcs hsimd
  demote_pts sp + 0x0a0#64, xeddsaScalarA sk, ha_len; demote_pts sp + 0x250#64, r, hr_len
  demote_pts sp + 0x360#64, h, hh_len; demote_pts sp + 0x380#64, r, hr_len; demote_pts sp + 0x470#64, ha, hha_len
  have hm060 := (ptsToUninit_eq_segments [0x040, 32, 0x190, 32] (sp + 0x060#64) (by decide)).symm
  have hm290 := (ptsToUninit_eq_segments [128, 64, 16, 32, 32, 176] (sp + 0x290#64) (by decide)).symm
  have hm470 := (ptsToUninit_eq_segments [32, 64] (sp + 0x470#64) (by decide)).symm
  simp only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at hm060 hm290 hm470
  refine reaches_eq_frame hm060 (by sep_perm) (reaches_eq_frame hm290 (by sep_perm) (reaches_eq_frame hm470 (by sep_perm) ?_))
  sym_bind_regs rb3f4
  refine Reaches.mono_pre ?_ (xeddsa_pack_epilogue_3f4_ok (rb0 := rb0) (rb := rb3f4) hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte hctx hpool hstack hsp h1328 houtBnd hmsg_bit rfl rfl rfl rfl rfl hsimd)
  dsimp only [ha, h, fullData, capR, r, H2Outer]; sep_perm

set_option maxHeartbeats 400000 in
private theorem xeddsa_hash2_tail_364_ok
    (hmsg64 : 64 ≤ msg.length) (hmsgBnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = outResultPtr) (hx20 : rb.x20 = BitVec.ofNat 64 ((msg.length - 64) % 128))
    (hx21 : rb.x21 = msgPtr + 0x40#64) (hx22 : rb.x22 = rb0.sp - 0xe0#64)
    (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64) (hx25 : rb.x25 = BitVec.ofNat 64 (128 * ((msg.length - 64) / 128))) (hsimd : Simd8Eq rb rb0) :
    let sp := rb0.sp - 0x530#64; let r := xeddsaNonceR sk msg tape; let capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
    let nb := (msg.length - 64) / 128; let st0 := sha512CompressState sha512IV (capR ++ xeddsaCapA sk ++ msg.take 64)
    let st := (chunks128 nb ((msg.drop 64).take (128 * nb))).foldl sha512CompressState st0
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x364#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗ ptsToUninit (sp + 0x060#64) 0x040 ∗ ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
       ptsToUninit (sp + 0x0c0#64) 0x190 ∗ ptsTo (sp + 0x250#64) .full r ∗ ptsTo (sp + 0x270#64) .full capR ∗ ptsToUninit (sp + 0x290#64) 127 ∗
       ptsTo (sp + 0x30f#64) .full [0#8] ∗ ptsTo (sp + 0x310#64) .full (sha512StateBytes st) ∗ ptsTo (sp + 0x350#64) .full (leBytes64 (BitVec.ofNat 64 (1 + nb)) ++ leBytes64 0#64) ∗
       ptsToUninit (sp + 0x360#64) 0x170 ∗ H2Outer γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr nextPtr sk msg tape rb0 R)
      (H2Post γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape stackNeed rb0 ctx R) := by
  dsimp only [H2Outer]; have hcode := ctx_code_xeddsa hctx; have v374 := hpl.ven_xeddsa_none (off := 0x0374)
  have hsp_lt := rb0.sp.isLt; set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := sp530_bnd h1328
  have hsp_al16 : sp.toNat % 16 = 0 := sp530_al16 hsp h1328
  set r := xeddsaNonceR sk msg tape; set capR := encodeEd (edSmul (leBytesToNat r) edBasepoint); have hcapR_len : capR.length = 32 := encodeEd_len _
  set nb := (msg.length - 64) / 128; set remLen := (msg.length - 64) % 128; have hrem_lt : remLen < 128 := Nat.mod_lt _ (by decide)
  have hrb : { rb with sp := sp, x29 := rb0.sp - 0x60#64, x19 := outResultPtr, x20 := BitVec.ofNat 64 remLen, x21 := msgPtr + 0x40#64, x22 := rb0.sp - 0xe0#64, x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64, x25 := BitVec.ofNat 64 (128 * nb) } = rb := by
    dsimp only [sp] at hsp_rb ⊢; rw [← hsp_rb, ← hfp_rb, ← hx19, ← hx20, ← hx21, ← hx22, ← hx23, ← hx25]
  rw [← hrb]; have hmsg_split := ptsTo_split_k msgPtr dqMsg msg (64 + 128 * nb) (by pm_omega) hmsgBnd; refine reaches_eq_frame hmsg_split (by sep_perm) ?_
  have hu_rem : ptsToUninit (sp + 0x290#64) 127 = (ptsToUninit (sp + 0x290#64) remLen ∗ ptsToUninit ((sp + 0x290#64) + BitVec.ofNat 64 remLen) (127 - remLen)) := by
    have h1 := ptsToUninit_add (addr := sp + 0x290#64) (m := remLen) (n := 127 - remLen) (by pm_omega); rwa [show remLen + (127 - remLen) = 127 by pm_omega] at h1
  refine reaches_eq_frame hu_rem (by sep_perm) ?_; sym_block to 0x374
  have hrem_toNat : (BitVec.ofNat 64 remLen).toNat = remLen := by simp; pm_omega
  rw [show (BitVec.ofNat 64 remLen).truncate 8 = BitVec.ofNat 8 remLen by apply BitVec.eq_of_toNat_eq; simp, ← hrem_toNat]
  have htail_len : (msg.drop (64 + 128 * nb)).length = (BitVec.ofNat 64 remLen).toNat := by rw [hrem_toNat]; simp [remLen]; pm_omega
  sym_call (memcpy_from_ctx hpl hctx dqMsg (msg.drop (64 + 128 * nb))); have hsimd := step_simd hcs hsimd; rw [hrem_toNat]
  refine reaches_eq_frame hmsg_split.symm (by sep_perm) ?_
  have ⟨hnblk, hst_eq, hrem_eq⟩ := sha512Stream0_ge64_eq hcapR_len (xeddsaCapA_length sk) hmsg64 sha512IV
  have hdrop_eq : msg.drop (64 + 128 * nb) = (capR ++ xeddsaCapA sk ++ msg).drop (128 * ((capR ++ xeddsaCapA sk ++ msg).length / 128)) := by rw [← hrem_eq, List.drop_drop]
  rw [← hnblk, hst_eq, hdrop_eq, show remLen = ((capR ++ xeddsaCapA sk ++ msg).drop (128 * ((capR ++ xeddsaCapA sk ++ msg).length / 128))).length by rw [← hdrop_eq]; simp [remLen]; pm_omega]
  sym_bind_regs rb378
  refine Reaches.mono_pre ?_ (xeddsa_finalize_378_ok (rb0 := rb0) (rb := rb378) hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte hctx hpool hstack hsp h1328 houtBnd hmsg_bit hhw_bit hhwcap rfl rfl rfl rfl rfl hsimd)
  dsimp only [capR, r, H2Outer]; sep_perm

set_option maxHeartbeats 400000 in
private theorem xeddsa_hash2_ge64_328_ok
    (st0 : List.Vector (BitVec 64) 8)
    (hst0 : st0 = sha512CompressState sha512IV
      (encodeEd (edSmul (leBytesToNat (xeddsaNonceR sk msg tape)) edBasepoint) ++
        xeddsaCapA sk ++ msg.take 64))
    (hmsg64 : 64 ≤ msg.length) (_hmsgLt : msg.length < 2 ^ 61)
    (hmsgBnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = outResultPtr) (hx20 : rb.x20 = BitVec.ofNat 64 msg.length)
    (hx21 : rb.x21 = msgPtr + 0x40#64) (hx22 : rb.x22 = rb0.sp - 0xe0#64)
    (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64)
    (hx24 : rb.x24 = (rb0.sp - 0x530#64) + 0x290#64) (hsimd : Simd8Eq rb rb0) :
    let sp := rb0.sp - 0x530#64; let r := xeddsaNonceR sk msg tape; let capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x328#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗ ptsToUninit (sp + 0x060#64) 0x040 ∗ ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
       ptsToUninit (sp + 0x0c0#64) 0x190 ∗ ptsTo (sp + 0x250#64) .full r ∗ ptsTo (sp + 0x270#64) .full capR ∗ ptsToUninit (sp + 0x290#64) 128 ∗
       sha512StateAt (sp + 0x310#64) .full st0 ∗ ptsTo (sp + 0x350#64) .full (leBytes64 1#64) ∗ ptsTo (sp + 0x358#64) .full (leBytes64 0#64) ∗
       ptsToUninit (sp + 0x360#64) 0x170 ∗ H2Outer γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr nextPtr sk msg tape rb0 R)
      (H2Post γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape stackNeed rb0 ctx R) := by
  dsimp only [H2Outer]; have hcode := ctx_code_xeddsa hctx; have v360 := hpl.ven_xeddsa_none (off := 0x0360)
  have hsp_lt := rb0.sp.isLt; set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := sp530_bnd h1328
  have hsp_al16 : sp.toNat % 16 = 0 := sp530_al16 hsp h1328
  set r := xeddsaNonceR sk msg tape; set capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
  have hrb : { rb with sp := sp, x29 := rb0.sp - 0x60#64, x19 := outResultPtr, x20 := BitVec.ofNat 64 msg.length, x21 := msgPtr + 0x40#64, x22 := rb0.sp - 0xe0#64, x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64, x24 := sp + 0x290#64 } = rb := by
    dsimp only [sp] at hsp_rb hx24 ⊢; rw [← hx24, ← hsp_rb, ← hfp_rb, ← hx19, ← hx20, ← hx21, ← hx22, ← hx23]
  rw [← hrb]; split_uninit sp 656 127 1; sym_block to 0x33c
  rw [bv_sub64_ofNat (b := 64) hmsg64 (by pm_omega), bv_lsr7_eq (by pm_omega), bv_and_align128_eq (by pm_omega), bv_and_mod128_eq (by pm_omega)]
  set nb := (msg.length - 64) / 128; sym_branch hcbz
  · have hnb0 : nb = 0 := by have h1 := congrArg BitVec.toNat (beq_iff_eq.mp hcbz); simp at h1; pm_omega
    have hm_cnt := ptsTo_merge_cnt16 (sp + 0x350#64) 1#64 0#64; rw [show (sp + 0x350#64) + 8#64 = sp + 0x358#64 by rw [BitVec.add_assoc]; rfl] at hm_cnt
    refine reaches_eq_frame hm_cnt (by sep_perm) ?_; dsimp only [sha512StateAt]
    have hst_nb0 : (chunks128 nb ((msg.drop 64).take (128 * nb))).foldl sha512CompressState st0 = st0 := by rw [hnb0, chunks128_zero]; rfl
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 (1 + nb) by rw [hnb0], ← hst_nb0, hst0]
    sym_bind_regs rb364
    refine Reaches.mono_pre ?_ (xeddsa_hash2_tail_364_ok (rb0 := rb0) (rb := rb364) hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte hctx hpool hstack hsp h1328 houtBnd hmsg_bit hhw_bit hhwcap hmsg64 hmsgBnd rfl rfl rfl rfl rfl rfl rfl rfl hsimd)
    dsimp only [nb, capR, r, H2Outer]; sep_perm
  · sym_block to 0x360
    have hcc : decide (1 + (BitVec.ofNat 64 nb).toNat < 18446744073709551616) = true := by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : nb < 2 ^ 64)]; exact decide_eq_true (by pm_omega)
    rw [hcc, show (if true = true then (0#64 : BitVec 64) else 1#64) = 0#64 from rfl, ← BitVec.ofNat_add]
    have hmsg_split64 := ptsTo_split_k msgPtr dqMsg msg 64 hmsg64 hmsgBnd; refine reaches_eq_frame hmsg_split64 (by sep_perm) ?_
    have hmid_split := ptsTo_split_k (msgPtr + 64#64) dqMsg (msg.drop 64) (128 * nb) (by simp [nb]; pm_omega) (by simp; exact bv_off_bnd (off := 64#64) hmsgBnd (by change 64 + _ ≤ _; pm_omega))
    refine reaches_eq_frame hmid_split (by sep_perm) ?_
    sym_call (compress512_sym_ok hpl.compress512 (ctx_compress512 hctx) hhw_bit hhwcap (sp + 0x310#64) (msgPtr + 64#64) dqMsg st0 ((msg.drop 64).take (128 * nb)) nb)
    have hsimd := step_simd hcs hsimd; dsimp only [sha512StateAt]
    rw [chunks128_spec_eq (by simp [nb]; pm_omega : ((msg.drop 64).take (128 * nb)).length = 128 * nb), hst0]
    have hm_cnt := ptsTo_merge_cnt16 (sp + 0x350#64) (BitVec.ofNat 64 (1 + nb)) 0#64
    rw [show (sp + 0x350#64) + 8#64 = sp + 0x358#64 by rw [BitVec.add_assoc]; rfl] at hm_cnt
    refine reaches_eq_frame hmid_split.symm (by sep_perm) (reaches_eq_frame hmsg_split64.symm (by sep_perm) (reaches_eq_frame hm_cnt (by sep_perm) ?_))
    sym_bind_regs rb364
    refine Reaches.mono_pre ?_ (xeddsa_hash2_tail_364_ok (rb0 := rb0) (rb := rb364) hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte hctx hpool hstack hsp h1328 houtBnd hmsg_bit hhw_bit hhwcap hmsg64 hmsgBnd rfl rfl rfl rfl rfl rfl rfl rfl hsimd)
    dsimp only [nb, capR, r, H2Outer]; sep_perm

set_option maxHeartbeats 400000 in
private theorem xeddsa_hash2_ge64_2f8_ok
    (hmsg64 : 64 ≤ msg.length) (hmsgLt : msg.length < 2 ^ 61)
    (hmsgBnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = outResultPtr) (hx20 : rb.x20 = BitVec.ofNat 64 msg.length)
    (hx21 : rb.x21 = msgPtr) (hx22 : rb.x22 = rb0.sp - 0xe0#64)
    (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64)
    (hx24 : rb.x24 = (rb0.sp - 0x530#64) + 0x290#64) (hsimd : Simd8Eq rb rb0) :
    let sp := rb0.sp - 0x530#64; let r := xeddsaNonceR sk msg tape; let capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x2f8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗ ptsToUninit (sp + 0x060#64) 0x040 ∗ ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
       ptsToUninit (sp + 0x0c0#64) 0x190 ∗ ptsTo (sp + 0x250#64) .full r ∗ ptsTo (sp + 0x270#64) .full capR ∗
       ptsTo (sp + 0x290#64) .full (capR ++ xeddsaCapA sk) ∗ ptsToUninit (sp + 0x2d0#64) 64 ∗
       ptsTo (sp + 0x310#64) .full (sha512StateBytes sha512IV) ∗ ptsTo (sp + 0x350#64) .full (leBytes64 0#64) ∗
       ptsTo (sp + 0x358#64) .full (leBytes64 0#64) ∗ ptsToUninit (sp + 0x360#64) 0x170 ∗
       H2Outer γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr nextPtr sk msg tape rb0 R)
      (H2Post γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape stackNeed rb0 ctx R) := by
  dsimp only [H2Outer]; have hcode := ctx_code_xeddsa hctx; have v324 := hpl.ven_xeddsa_none (off := 0x0324)
  have hsp_lt := rb0.sp.isLt; set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := sp530_bnd h1328
  have hsp_al16 : sp.toNat % 16 = 0 := sp530_al16 hsp h1328
  set r := xeddsaNonceR sk msg tape; set capR := encodeEd (edSmul (leBytesToNat r) edBasepoint); have hcapR_len : capR.length = 32 := encodeEd_len _
  have hrb : { rb with sp := sp, x29 := rb0.sp - 0x60#64, x19 := outResultPtr, x20 := BitVec.ofNat 64 msg.length, x21 := msgPtr, x22 := rb0.sp - 0xe0#64, x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64, x24 := sp + 0x290#64 } = rb := by
    dsimp only [sp] at hsp_rb hx24 ⊢; rw [← hx24, ← hsp_rb, ← hfp_rb, ← hx19, ← hx20, ← hx21, ← hx22, ← hx23]
  rw [← hrb]; split_uninit sp 720 32 32
  have hmsg_split64 := ptsTo_split_k msgPtr dqMsg msg 64 hmsg64 hmsgBnd; refine reaches_eq_frame hmsg_split64 (by sep_perm) ?_
  have htake64_len : (msg.take 64).length = 64 := by simp; pm_omega
  sym_block to 0x324
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl, readSlice_pair32 0 (by pm_omega), readSlice_pair32 32 (by pm_omega),
      List.drop_zero, List.take_of_length_le (by simp [htake64_len] : ((msg.take 64).drop 32).length ≤ 32)]
  set blk0 := capR ++ xeddsaCapA sk ++ msg.take 64; have hblk0_len : blk0.length = 128 := by simp [blk0, hcapR_len, htake64_len]
  have hm_blk0 : (ptsTo (sp + 0x290#64) .full (capR ++ xeddsaCapA sk) ∗ ptsTo (sp + 0x2d0#64) .full ((msg.take 64).take 32) ∗ ptsTo (sp + 0x2f0#64) .full ((msg.take 64).drop 32)) = ptsTo (sp + 0x290#64) .full blk0 := by
    rw [show sp + 0x2d0#64 = (sp + 0x290#64) + 64#64 by rw [BitVec.add_assoc]; rfl, show sp + 0x2f0#64 = (sp + 0x290#64) + 96#64 by rw [BitVec.add_assoc]; rfl, ← sepConj_assoc,
        ptsTo_merge_at (sp + 0x290#64) .full (capR ++ xeddsaCapA sk) _ 64 (by simp [hcapR_len]) (by simp [htake64_len]),
        ptsTo_merge_at (sp + 0x290#64) .full _ _ 96 (by simp [hcapR_len, htake64_len]) (by simp [htake64_len])]
    congr 1; simp only [blk0, List.append_assoc, List.take_append_drop]
  refine reaches_eq_frame hm_blk0 (by sep_perm) ?_
  rw [show ptsTo (sp + 0x310#64) .full (sha512StateBytes sha512IV) = sha512StateAt (sp + 0x310#64) .full sha512IV from rfl]
  sym_call (compress512_sym_ok hpl.compress512 (ctx_compress512 hctx) hhw_bit hhwcap (sp + 0x310#64) (sp + 0x290#64) .full sha512IV blk0 1)
  have hsimd := step_simd hcs hsimd
  rw [chunks128_spec_eq (by pm_omega : blk0.length = 128 * 1), chunks128_one hblk0_len, List.foldl_cons, List.foldl_nil]
  demote_pts sp + 0x290#64, blk0, hblk0_len
  refine reaches_eq_frame hmsg_split64.symm (by sep_perm) ?_
  sym_bind_regs rb328
  refine Reaches.mono_pre ?_ (xeddsa_hash2_ge64_328_ok (rb0 := rb0) (rb := rb328) hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte hctx hpool hstack hsp h1328 houtBnd hmsg_bit hhw_bit hhwcap (sha512CompressState sha512IV blk0) rfl hmsg64 hmsgLt hmsgBnd rfl rfl rfl rfl rfl rfl rfl rfl hsimd)
  dsimp only [blk0, capR, r, H2Outer]; sep_perm

set_option maxHeartbeats 400000 in
private theorem xeddsa_hash2_le63_2dc_ok
    (hmsg63 : msg.length ≤ 63) (hmsgBnd : msgPtr.toNat + msg.length ≤ 2 ^ 64)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = outResultPtr) (hx20 : rb.x20 = BitVec.ofNat 64 msg.length)
    (hx21 : rb.x21 = msgPtr) (hx22 : rb.x22 = rb0.sp - 0xe0#64)
    (hx23 : rb.x23 = ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64)
    (hx24 : rb.x24 = (rb0.sp - 0x530#64) + 0x290#64) (hsimd : Simd8Eq rb rb0) :
    let sp := rb0.sp - 0x530#64; let r := xeddsaNonceR sk msg tape; let capR := encodeEd (edSmul (leBytesToNat r) edBasepoint)
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x2dc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗ ptsToUninit (sp + 0x060#64) 0x040 ∗ ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
       ptsToUninit (sp + 0x0c0#64) 0x190 ∗ ptsTo (sp + 0x250#64) .full r ∗ ptsTo (sp + 0x270#64) .full capR ∗
       ptsTo (sp + 0x290#64) .full (capR ++ xeddsaCapA sk) ∗ ptsToUninit (sp + 0x2d0#64) 64 ∗
       ptsTo (sp + 0x310#64) .full (sha512StateBytes sha512IV) ∗ ptsTo (sp + 0x350#64) .full (leBytes64 0#64) ∗
       ptsTo (sp + 0x358#64) .full (leBytes64 0#64) ∗ ptsToUninit (sp + 0x360#64) 0x170 ∗
       H2Outer γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr nextPtr sk msg tape rb0 R)
      (H2Post γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape stackNeed rb0 ctx R) := by
  dsimp only [H2Outer]; have hcode := ctx_code_xeddsa hctx; have v2e8 := hpl.ven_xeddsa_none (off := 0x02e8)
  have hsp_lt := rb0.sp.isLt; set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := sp530_bnd h1328
  have hsp_al16 : sp.toNat % 16 = 0 := sp530_al16 hsp h1328
  set r := xeddsaNonceR sk msg tape; set capR := encodeEd (edSmul (leBytesToNat r) edBasepoint); have hcapR_len : capR.length = 32 := encodeEd_len _
  have hrb : { rb with sp := sp, x29 := rb0.sp - 0x60#64, x19 := outResultPtr, x20 := BitVec.ofNat 64 msg.length, x21 := msgPtr, x22 := rb0.sp - 0xe0#64, x23 := ((xeddsaCapA sk).getD 31 0#8).zeroExtend 64, x24 := sp + 0x290#64 } = rb := by
    dsimp only [sp] at hsp_rb hx24 ⊢; rw [← hx24, ← hsp_rb, ← hfp_rb, ← hx19, ← hx20, ← hx21, ← hx22, ← hx23]
  rw [← hrb]
  have hu_msg : ptsToUninit (sp + 0x2d0#64) 64 = (ptsToUninit (sp + 0x2d0#64) msg.length ∗ ptsToUninit ((sp + 0x2d0#64) + BitVec.ofNat 64 msg.length) (63 - msg.length) ∗ ptsToUninit (sp + 0x30f#64) 1) := by
    rw [show ptsToUninit (sp + 0x2d0#64) 64 = ptsToUninit (sp + 0x2d0#64) (63 + 1) from rfl, ptsToUninit_add (by decide),
        show (sp + 0x2d0#64) + 63#64 = sp + 0x30f#64 by rw [BitVec.add_assoc]; rfl, show (63 : Nat) = msg.length + (63 - msg.length) by pm_omega, ptsToUninit_add (by pm_omega), Nat.add_sub_cancel_left, sepConj_assoc]
  refine reaches_eq_frame hu_msg (by sep_perm) ?_; sym_block to 0x2e8
  have hml_toNat : (BitVec.ofNat 64 msg.length).toNat = msg.length := by simp; pm_omega
  rw [← hml_toNat]; sym_call (memcpy_from_ctx hpl hctx dqMsg msg); have hsimd := step_simd hcs hsimd; sym_open_inv as ⟨_⟩; rw [hml_toNat]
  sym_block to 0x2f4; sym_step; set fullData := capR ++ xeddsaCapA sk ++ msg
  have hfd_len : fullData.length = 64 + msg.length := by simp [fullData, hcapR_len]; pm_omega
  have hbl0 : fullData.length / 128 = 0 := Nat.div_eq_of_lt (by pm_omega)
  have hm_fd : (ptsTo (sp + 0x290#64) .full (capR ++ xeddsaCapA sk) ∗ ptsTo (sp + 0x2d0#64) .full msg) = ptsTo (sp + 0x290#64) .full fullData := by
    rw [show sp + 0x2d0#64 = (sp + 0x290#64) + 64#64 by rw [BitVec.add_assoc]; rfl, ptsTo_merge_at (sp + 0x290#64) .full _ msg 64 (by simp [hcapR_len]) (by pm_omega)]
  have hm_cnt := ptsTo_merge_cnt16 (sp + 0x350#64) 0#64 0#64; rw [show (sp + 0x350#64) + 8#64 = sp + 0x358#64 by rw [BitVec.add_assoc]; rfl] at hm_cnt
  refine reaches_eq_frame hm_fd (by sep_perm) (reaches_eq_frame hm_cnt (by sep_perm) ?_)
  rw [show (sp + 0x2d0#64) + BitVec.ofNat 64 msg.length = (sp + 0x290#64) + BitVec.ofNat 64 fullData.length by
      rw [hfd_len, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 2; pm_omega,
      show 63 - msg.length = 127 - fullData.length by pm_omega, orr_w20_64_eq (by pm_omega : msg.length < 64), ← hfd_len,
      show ptsTo (sp + 0x290#64) .full fullData = ptsTo (sp + 0x290#64) .full (fullData.drop (128 * (fullData.length / 128))) by rw [hbl0]; simp,
      show ptsToUninit ((sp + 0x290#64) + BitVec.ofNat 64 fullData.length) (127 - fullData.length) =
        ptsToUninit ((sp + 0x290#64) + BitVec.ofNat 64 (fullData.drop (128 * (fullData.length / 128))).length) (127 - (fullData.drop (128 * (fullData.length / 128))).length) by rw [hbl0]; simp,
      show ptsTo (sp + 0x30f#64) .full [BitVec.ofNat 8 fullData.length] = ptsTo (sp + 0x30f#64) .full [BitVec.ofNat 8 (fullData.drop (128 * (fullData.length / 128))).length] by rw [hbl0]; simp,
      show leBytes64 0#64 ++ leBytes64 0#64 = leBytes64 (BitVec.ofNat 64 (fullData.length / 128)) ++ leBytes64 0#64 by rw [hbl0],
      show sha512IV = (chunks128 (fullData.length / 128) (fullData.take (128 * (fullData.length / 128)))).foldl sha512CompressState sha512IV by rw [hbl0, chunks128_zero]; rfl]
  sym_bind_regs rb378
  refine Reaches.mono_pre ?_ (xeddsa_finalize_378_ok (rb0 := rb0) (rb := rb378) hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte hctx hpool hstack hsp h1328 houtBnd hmsg_bit hhw_bit hhwcap rfl rfl rfl rfl rfl hsimd)
  dsimp only [fullData, capR, r, H2Outer]; sep_perm

end H2Conts

set_option maxHeartbeats 400000 in
private theorem xeddsa_hash2_reload_2a8_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    {outResultPtr msgPtr : BitVec 64} {msg capR capA : List (BitVec 8)} {stackNeed : Nat}
    {rb0 rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0)
    (h1328 : 0x530 ≤ rb0.sp.toNat) (hmsgLt : msg.length < 2 ^ 61)
    (hcapR_len : capR.length = 32) (hcapA_len : capA.length = 32)
    (hsp_rb : rb.sp = rb0.sp - 0x530#64) (hfp_rb : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = outResultPtr) (hx20 : rb.x20 = BitVec.ofNat 64 msg.length)
    (hx21 : rb.x21 = msgPtr) (hx22 : rb.x22 = rb0.sp - 0xe0#64)
    (hx23 : rb.x23 = (capA.getD 31 0#8).zeroExtend 64) (hsimd : Simd8Eq rb rb0)
    (hge64 :
      let sp := rb0.sp - 0x530#64
      ∀ (_ : 64 ≤ msg.length) (rb' : MachineRegs),
        rb'.sp = sp → rb'.x29 = rb0.sp - 0x60#64 → rb'.x19 = outResultPtr →
        rb'.x20 = BitVec.ofNat 64 msg.length → rb'.x21 = msgPtr → rb'.x22 = rb0.sp - 0xe0#64 →
        rb'.x23 = (capA.getD 31 0#8).zeroExtend 64 → rb'.x24 = sp + 0x290#64 → Simd8Eq rb' rb0 →
        Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x2f8#64)
          (ctx ∗ regsOwn rb' ∗ StackBelow sp (stackNeed - 0x530) ∗ ptsToUninit sp 0x040 ∗ ptsToUninit (sp + 0x0c0#64) 0x190 ∗
           ptsTo (sp + 0x270#64) .full capR ∗ ptsTo (sp + 0x290#64) .full (capR ++ capA) ∗ ptsToUninit (sp + 0x2d0#64) 64 ∗
           ptsTo (sp + 0x310#64) .full (sha512StateBytes sha512IV) ∗ ptsTo (sp + 0x350#64) .full (leBytes64 0#64) ∗
           ptsTo (sp + 0x358#64) .full (leBytes64 0#64) ∗ ptsToUninit (sp + 0x360#64) 0x170 ∗ R) post)
    (hle63 :
      let sp := rb0.sp - 0x530#64
      ∀ (_ : msg.length ≤ 63) (rb' : MachineRegs),
        rb'.sp = sp → rb'.x29 = rb0.sp - 0x60#64 → rb'.x19 = outResultPtr →
        rb'.x20 = BitVec.ofNat 64 msg.length → rb'.x21 = msgPtr → rb'.x22 = rb0.sp - 0xe0#64 →
        rb'.x23 = (capA.getD 31 0#8).zeroExtend 64 → rb'.x24 = sp + 0x290#64 → Simd8Eq rb' rb0 →
        Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x2dc#64)
          (ctx ∗ regsOwn rb' ∗ StackBelow sp (stackNeed - 0x530) ∗ ptsToUninit sp 0x040 ∗ ptsToUninit (sp + 0x0c0#64) 0x190 ∗
           ptsTo (sp + 0x270#64) .full capR ∗ ptsTo (sp + 0x290#64) .full (capR ++ capA) ∗ ptsToUninit (sp + 0x2d0#64) 64 ∗
           ptsTo (sp + 0x310#64) .full (sha512StateBytes sha512IV) ∗ ptsTo (sp + 0x350#64) .full (leBytes64 0#64) ∗
           ptsTo (sp + 0x358#64) .full (leBytes64 0#64) ∗ ptsToUninit (sp + 0x360#64) 0x170 ∗ R) post) :
    let sp := rb0.sp - 0x530#64
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x2a8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (stackNeed - 0x530) ∗ ptsTo sp .full xeddsaSavedIvBytes ∗
       ptsToUninit (sp + 0x0c0#64) 0x0a0 ∗ ptsTo (sp + 0x160#64) .full capA ∗ ptsToUninit (sp + 0x180#64) 0x0d0 ∗
       ptsTo (sp + 0x270#64) .full capR ∗ ptsToUninit (sp + 0x290#64) 576 ∗ R) post := by
  dsimp only; have hcode := ctx_code_xeddsa hctx
  have hsp_lt := rb0.sp.isLt; set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := sp530_bnd h1328
  have hsp_al16 : sp.toNat % 16 = 0 := sp530_al16 hsp h1328
  have hrb : { rb with sp := sp, x29 := rb0.sp - 0x60#64, x19 := outResultPtr, x20 := BitVec.ofNat 64 msg.length, x21 := msgPtr, x22 := rb0.sp - 0xe0#64, x23 := (capA.getD 31 0#8).zeroExtend 64 } = rb := by
    dsimp only [sp] at hsp_rb ⊢; rw [← hsp_rb, ← hfp_rb, ← hx19, ← hx20, ← hx21, ← hx22, ← hx23]
  rw [← hrb]
  have h290_segs := ptsToUninit_eq_segments [32, 32, 64, 32, 32, 8, 8, 368] (sp + 0x290#64) (by decide)
  simp only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at h290_segs; sep_rw [Entails.of_eq h290_segs]
  sym_block to 0x2d8
  rw [leBytes128_pair32 hcapR_len, leBytes128_pair32 hcapA_len]
  demote_pts sp, xeddsaSavedIvBytes, xeddsaSavedIvBytes_length; demote_pts sp + 0x160#64, capA, hcapA_len
  have hm0c0 := (ptsToUninit_eq_segments [0x0a0, 32, 0x0d0] (sp + 0x0c0#64) (by decide)).symm
  simp only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at hm0c0; refine reaches_eq_frame hm0c0 (by sep_perm) ?_
  have hm_iv : (ptsTo (sp + 0x310#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xeddsaSavedIvBytes 32 32) 16) ++ leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xeddsaSavedIvBytes 32 32) 0)) ∗
      ptsTo (sp + 0x330#64) .full (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xeddsaSavedIvBytes 0 32) 16) ++ leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xeddsaSavedIvBytes 0 32) 0))) = ptsTo (sp + 0x310#64) .full (sha512StateBytes sha512IV) := by
    rw [show sp + 0x330#64 = (sp + 0x310#64) + 32#64 by rw [BitVec.add_assoc]; rfl, ptsTo_merge_at (sp + 0x310#64) .full _ _ 32 (by decide) (by decide), xeddsaSavedIvBytes_restore]
  have hm_RA : (ptsTo (sp + 0x290#64) .full capR ∗ ptsTo (sp + 0x2b0#64) .full capA) = ptsTo (sp + 0x290#64) .full (capR ++ capA) := by
    rw [show sp + 0x2b0#64 = (sp + 0x290#64) + 32#64 by rw [BitVec.add_assoc]; rfl, ptsTo_merge_at (sp + 0x290#64) .full capR capA 32 hcapR_len (by pm_omega)]
  refine reaches_eq_frame hm_iv (by sep_perm) (reaches_eq_frame hm_RA (by sep_perm) ?_); sym_branch hbr_hi
  · have hmsg64 : 64 ≤ msg.length := by rw [decide_eq_true_iff, BitVec.lt_def] at hbr_hi; simp at hbr_hi; pm_omega
    sym_bind_regs rb2f8; refine Reaches.mono_pre (by sep_perm) (hge64 hmsg64 rb2f8 rfl rfl rfl rfl rfl rfl rfl rfl hsimd)
  · have hmsg63 : msg.length ≤ 63 := by rw [decide_eq_false_iff_not, BitVec.lt_def] at hbr_hi; simp at hbr_hi; pm_omega
    sym_bind_regs rb2dc; refine Reaches.mono_pre (by sep_perm) (hle63 hmsg63 rb2dc rfl rfl rfl rfl rfl rfl rfl rfl hsimd)

set_option maxHeartbeats 400000 in
private theorem xeddsa_hash2_mul_28c_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : KeygenCryptoPlacement pl) (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    {outResultPtr msgPtr : BitVec 64} {r capA msg : List (BitVec 8)} {stackNeed : Nat}
    {rb0 rbM : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0) (h1328 : 0x530 ≤ rb0.sp.toNat)
    (hr_len : r.length = 32) (hr_lt255 : leBytesToNat r < 2 ^ 255)
    (hsp_rb : rbM.sp = rb0.sp - 0x530#64) (hfp_rb : rbM.x29 = rb0.sp - 0x60#64)
    (hx19 : rbM.x19 = outResultPtr) (hx20 : rbM.x20 = BitVec.ofNat 64 msg.length)
    (hx21 : rbM.x21 = msgPtr) (hx22 : rbM.x22 = rb0.sp - 0xe0#64)
    (hx23 : rbM.x23 = (capA.getD 31 0#8).zeroExtend 64)
    (hx24 : rbM.x24 = (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64)
    (hsimd : Simd8Eq rbM rb0)
    (hcont :
      let sp := rb0.sp - 0x530#64
      ∀ rb2a8 : MachineRegs,
        rb2a8.sp = sp → rb2a8.x29 = rb0.sp - 0x60#64 → rb2a8.x19 = outResultPtr →
        rb2a8.x20 = BitVec.ofNat 64 msg.length → rb2a8.x21 = msgPtr → rb2a8.x22 = rb0.sp - 0xe0#64 →
        rb2a8.x23 = (capA.getD 31 0#8).zeroExtend 64 → Simd8Eq rb2a8 rb0 →
        Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x2a8#64)
          (ctx ∗ regsOwn rb2a8 ∗ StackBelow sp (stackNeed - 0x530) ∗
           ptsTo (sp + 0x250#64) .full r ∗
           ptsTo (sp + 0x270#64) .full (encodeEd (edSmul (leBytesToNat r) edBasepoint)) ∗
           ptsToUninit (sp + 0x290#64) 576 ∗ R) post) :
    let sp := rb0.sp - 0x530#64
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + 0x28c#64)
      (ctx ∗ regsOwn rbM ∗ StackBelow sp (stackNeed - 0x530) ∗
       ptsTo (sp + 0x250#64) .full r ∗ ptsToUninit (sp + 0x270#64) 0x260 ∗ R) post := by
  dsimp only; have hcode := ctx_code_xeddsa hctx; have hctx_curve := ctx_curve25519 hctx
  have hctx_ed : ctx ⊢ EdwardsLoadedCtx pl := Entails.trans hctx_curve (curve25519LoadedCtx_edwards pl)
  have hcurve := curve25519_holds hpl.curve25519
  have v298 := hpl.ven_xeddsa_none (off := 0x0298); have v2a4 := hpl.ven_xeddsa_none (off := 0x02a4)
  have hsp_lt := rb0.sp.isLt; set sp := rb0.sp - 0x530#64
  have hsp_bnd : sp.toNat + 0x530 ≤ 2 ^ 64 := sp530_bnd h1328
  have hsp_al16 : sp.toNat % 16 = 0 := sp530_al16 hsp h1328
  have hrb : { rbM with sp := sp, x29 := rb0.sp - 0x60#64, x19 := outResultPtr, x20 := BitVec.ofNat 64 msg.length, x21 := msgPtr, x22 := rb0.sp - 0xe0#64, x23 := (capA.getD 31 0#8).zeroExtend 64, x24 := (pl.symAddr ed25519BasepointTableSym) &&& 0xfffffffffffff000#64 } = rbM := by
    dsimp only [sp] at hsp_rb ⊢; rw [← hsp_rb, ← hfp_rb, ← hx19, ← hx20, ← hx21, ← hx22, ← hx23, ← hx24]
  rw [← hrb]
  have h270_segs := ptsToUninit_eq_segments [32, 240, 160, 176] (sp + 0x270#64) (by decide)
  simp only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at h270_segs; sep_rw [Entails.of_eq h270_segs]
  refine reaches_eq_frame (show ctx = ctx from rfl) (by sep_perm) ?_; refine reaches_intro_ctx_entails (hcurve.edwards.basepoint_table_ptr_ok hctx_ed) ?_
  unfold ed25519BasepointTableSym
  set bpSym := "_RNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants23ED25519_BASEPOINT_TABLE"
  have hbp_addr_eq : ptsToU64 (pl.symAddr bpSym) .discarded (pl.symAddr ed25519BasepointTableInnerSym) =
      ptsToU64 ((pl.symAddr bpSym &&& 0xfffffffffffff000#64) + AndOp.and (pl.symAddr bpSym) 0xfff#64) .discarded (pl.symAddr ed25519BasepointTableInnerSym) := by rw [bp_table_page_add]
  refine reaches_eq_frame hbp_addr_eq (by sep_perm) ?_; sym_block to 0x298
  refine reaches_drop_frame (A := ptsToU64 ((pl.symAddr bpSym &&& 0xfffffffffffff000#64) + AndOp.and (pl.symAddr bpSym) 0xfff#64) .discarded (pl.symAddr ed25519BasepointTableInnerSym)) (by sep_perm) ?_
  rw [hpl.curve25519.edwards.sym_bp_table_inner]
  sym_call (hcurve.edwards.scalar_mul_basepoint_table_ok (onExit := onExit) (sp + 0x380#64) (sp + 0x250#64) .full r hctx_ed)
  have hsimd := step_simd hcs hsimd; sym_open_inv as ⟨edPtR, hEdValidR⟩; sym_block to 0x2a4
  sym_call (hcurve.edwards.compress_ok (onExit := onExit) (sp + 0x270#64) (sp + 0x380#64) .full edPtR (edSmul (leBytesToNat r) edBasepoint) hctx_ed)
  have hsimd := step_simd hcs hsimd; demote_pts sp + 0x380#64, ed51Bytes edPtR, length_ed51Bytes edPtR
  have hm290 := (ptsToUninit_eq_segments [240, 160, 176] (sp + 0x290#64) (by decide)).symm
  simp only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd] at hm290; refine reaches_eq_frame hm290 (by sep_perm) ?_
  sym_bind_regs rb2a8; refine Reaches.mono_pre (by sep_perm) (hcont rb2a8 rfl rfl rfl rfl rfl rfl rfl hsimd)

set_option maxHeartbeats 600000 in
private theorem xeddsa_sign_hash2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl) (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) (hpool : ctx ⊢ deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
    (hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64) (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCalleeSpec hwcapVal 32 emp emp))
    {γ : GName} {gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat} {dqSk dqMsg dqTape : Dfrac}
    {outResultPtr privKeyPtr msgPtr coinsPtr nextPtr : BitVec 64} {sk : PrivateKey} {msg tape : List (BitVec 8)} {stackNeed : Nat} {rb0 rbM : MachineRegs} {R : SepProp}
    (hstack : 8192 ≤ stackNeed) (hsp : rb0.sp.toNat % 16 = 0) (houtBnd : outResultPtr.toNat + 24 ≤ 2 ^ 64)
    (hmsgLt : msg.length < 2 ^ 61) (hmsgBnd : msgPtr.toNat + msg.length ≤ 2 ^ 64) (hmid : XeddsaMidRegs pl sk msg outResultPtr msgPtr rb0 rbM) :
    let nowLen := min tape.length 64
    Reaches onExit (pl.atomAddr xeddsaSignMultipartAtom.id + xeddsaMidOff)
      (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x530#64) (stackNeed - 0x530) ∗ xeddsaMidStack rb0.sp sk msg tape rb0 ∗
       ptsToUninit outResultPtr 24 ∗ PrivateKeyAt privKeyPtr dqSk sk ∗ ptsTo msgPtr dqMsg msg ∗
       ptsTo nextPtr dqTape (tape.take nowLen) ∗ CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗ Sha512HwStorageInv pl ∗
       DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64) ∗ R)
      (H2Post γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape stackNeed rb0 ctx R) := by
  unfold xeddsaMidOff xeddsaMidStack; dsimp only
  have hsp_lt := rb0.sp.isLt; set sp := rb0.sp - 0x530#64
  refine Reaches.mono_pre (P' := ptsTo sp .full xeddsaSavedIvBytes ∗ _) (by sep_perm) ?_
  refine Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _) (ptsTo_va_bound (by intro h; have hl := xeddsaSavedIvBytes_length; simp [h] at hl))) fun hsp_va => ?_
  have h1328 : 0x530 ≤ rb0.sp.toNat := by rw [xeddsaSavedIvBytes_length] at hsp_va; unfold USER_VA_LIMIT at hsp_va; dsimp [sp] at hsp_va; exact bv_sp530_ge hsp_va
  refine reaches_msg_bit (msgPtr := msgPtr) (dqMsg := dqMsg) (msg := msg) (by sep_perm) fun hmsg_bit => ?_
  have hsimd : Simd8Eq rbM rb0 := ⟨hmid.d8_eq, hmid.d9_eq, hmid.d10_eq, hmid.d11_eq, hmid.d12_eq, hmid.d13_eq, hmid.d14_eq, hmid.d15_eq⟩
  let nowLen := min tape.length 64
  let Rtail : SepProp :=
    ptsToUninit outResultPtr 24 ∗ PrivateKeyAt privKeyPtr dqSk sk ∗ ptsTo msgPtr dqMsg msg ∗
    ptsTo nextPtr dqTape (tape.take nowLen) ∗ CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen) ∗ Sha512HwStorageInv pl ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64) ∗ R
  refine Reaches.mono_pre (by dsimp only [Rtail, nowLen]; sep_perm)
    (xeddsa_hash2_mul_28c_ok (r := xeddsaNonceR sk msg tape) (capA := xeddsaCapA sk) (msg := msg)
      (R := ptsTo sp .full xeddsaSavedIvBytes ∗ ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
        ptsToUninit (sp + 0x060#64) 0x040 ∗ ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
        ptsToUninit (sp + 0x0c0#64) 0x0a0 ∗ ptsTo (sp + 0x160#64) .full (xeddsaCapA sk) ∗
        ptsToUninit (sp + 0x180#64) 0x0d0 ∗ xeddsaSaveArea rb0.sp rb0 ∗ Rtail)
      hpl hctx hstack hsp h1328
      (xeddsaNonceR_length sk msg tape) (lt_trans (leBytesToNat_xeddsaNonceR_lt sk msg tape) edOrderL_lt_two_pow_255)
      hmid.sp_eq hmid.fp_eq hmid.x19_eq hmid.x20_eq hmid.x21_eq hmid.x22_eq hmid.x23_eq hmid.x24_eq hsimd
      fun rb2a8 hsp2a8 hfp2a8 hx19_2a8 hx20_2a8 hx21_2a8 hx22_2a8 hx23_2a8 hsimd2a8 =>
        Reaches.mono_pre (by sep_perm)
          (xeddsa_hash2_reload_2a8_ok (msg := msg)
            (capR := encodeEd (edSmul (leBytesToNat (xeddsaNonceR sk msg tape)) edBasepoint))
            (capA := xeddsaCapA sk)
            (R := ptsTo (sp + 0x040#64) .full (clampScalarBytes sk.bytes.toList) ∗
              ptsToUninit (sp + 0x060#64) 0x040 ∗ ptsTo (sp + 0x0a0#64) .full (xeddsaScalarA sk) ∗
              ptsTo (sp + 0x250#64) .full (xeddsaNonceR sk msg tape) ∗ xeddsaSaveArea rb0.sp rb0 ∗ Rtail)
            hctx hstack hsp h1328 hmsgLt (encodeEd_len _) (xeddsaCapA_length sk)
            hsp2a8 hfp2a8 hx19_2a8 hx20_2a8 hx21_2a8 hx22_2a8 hx23_2a8 hsimd2a8
            (fun hmsg64 rb2f8 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
              Reaches.mono_pre (by dsimp only [H2Outer, Rtail, nowLen]; sep_perm)
                (xeddsa_hash2_ge64_2f8_ok (rb0 := rb0) (rb := rb2f8) hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
                  hctx hpool hstack hsp h1328 houtBnd hmsg_bit hhw_bit hhwcap hmsg64 hmsgLt hmsgBnd h1 h2 h3 h4 h5 h6 h7 h8 h9))
            (fun hmsg63 rb2dc h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
              Reaches.mono_pre (by dsimp only [H2Outer, Rtail, nowLen]; sep_perm)
                (xeddsa_hash2_le63_2dc_ok (rb0 := rb0) (rb := rb2dc) hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
                  hctx hpool hstack hsp h1328 houtBnd hmsg_bit hhw_bit hhwcap hmsg63 hmsgBnd h1 h2 h3 h4 h5 h6 h7 h8 h9))))

end Hash2

/-! ## 4. Public Top-Level Contracts & `KeygenCryptoContracts` Bundle -/

public section

/-- End-to-end `AbiCallOk` on `xeddsaSignMultipartAtom`. -/
theorem xeddsa_sign_multipart_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl) (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γ : GName) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (dqSk dqMsg dqTape : Dfrac) (outResultPtr privKeyPtr msgPtr coinsPtr nextPtr : BitVec 64)
    (sk : PrivateKey) (msg tape : List (BitVec 8)) {stackNeed : Nat} (hstack : 8192 ≤ stackNeed := by decide)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) (hpool : ctx ⊢ deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
    (hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64) (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCalleeSpec hwcapVal 32 emp emp)) :
    AbiCallOk onExit (pl.atomAddr xeddsaSignMultipartAtom.id) ctx
      (xeddsaSignMultipartSpec γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape stackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = outResultPtr ∧ rb0.x1 = privKeyPtr ∧ rb0.x2 = msgPtr ∧ rb0.x3 = BitVec.ofNat 64 msg.length ∧ rb0.x4 = coinsPtr ∧
        outResultPtr.toNat + 24 ≤ 2 ^ 64 ∧ msg.length < 2 ^ 61 ∧ msgPtr.toNat + msg.length ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗ ptsToUninit outResultPtr 24 ∗ PrivateKeyAt privKeyPtr dqSk sk ∗ ptsTo msgPtr dqMsg msg ∗
       CoinsState pl dqTape nextPtr tape ∗ Sha512HwStorageInv pl ∗
       (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys + poolAllocPhys 64) (remSlots6400 + poolAllocSlots6400 64) ∗ emp)))
    (by dsimp only [xeddsaSignMultipartSpec]; sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hx4, houtBnd, hmsgLt, hmsgBnd⟩ => ?_
  refine xeddsa_sign_hash1_ok hpl hctx hhw_bit hhwcap hstack hsp hx0 hx1 hx2 hx3 hx4 hmsgLt hmsgBnd fun rbM hmid => ?_
  exact Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => by sep_cancel))
    (xeddsa_sign_hash2_ok (coinsPtr := coinsPtr) (R := emp) hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
      hctx hpool hhw_bit hhwcap hstack hsp houtBnd hmsgLt hmsgBnd hmid)

/-- Symbol-addressed contract for `calculate_signature_for_multipart_message`. -/
theorem xeddsa_sign_multipart_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl) (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γ : GName) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (dqSk dqMsg dqTape : Dfrac) (outResultPtr privKeyPtr msgPtr coinsPtr nextPtr : BitVec 64)
    (sk : PrivateKey) (msg tape : List (BitVec 8)) {stackNeed : Nat} (hstack : 8192 ≤ stackNeed := by decide)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) (hpool : ctx ⊢ deserPoolCtx muslDeps auxvPtr pairs randPtr rand16 secureByte)
    (hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64) (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx (hwcapCalleeSpec hwcapVal 32 emp emp)) :
    AbiCallOk onExit (pl.symAddr xeddsaSignMultipartSym) ctx
      (xeddsaSignMultipartSpec γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape stackNeed) := by
  rw [hpl.sym_xeddsa_sign]
  exact xeddsa_sign_multipart_atom_ok hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
    γ gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape hstack hctx hpool hhw_bit hhwcap

/-- Assembles `KeygenCryptoContracts pl` from `KeygenKeyPairGen`, `KeygenScalarFromHash`, and `KeygenXeddsaSign`. -/
theorem keygen_crypto_holds {pl : LinkPlacement} (hpl : KeygenCryptoPlacement pl) :
    KeygenCryptoContracts pl where
  placement := hpl
  keypair_generate_ok := fun dqTape outPtr coinsPtr nextPtr tape _ hstack hctx =>
    keypair_generate_coins_sym_ok hpl dqTape outPtr coinsPtr nextPtr tape hstack hctx
  scalar_from_hash_ok := fun outPtr hasherPtr rem st blockLen _ hstack hctx hhw_bit hhwcap =>
    scalar_from_hash_sha512_sym_ok hpl outPtr hasherPtr rem st blockLen hstack hctx hhw_bit hhwcap
  xeddsa_sign_multipart_ok := fun hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape _ hstack hctx hpool hhw_bit hhwcap =>
    xeddsa_sign_multipart_sym_ok hpl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 dqSk dqMsg dqTape outResultPtr privKeyPtr msgPtr coinsPtr nextPtr sk msg tape hstack hctx hpool hhw_bit hhwcap

end

end LibsignalBinary.Proofs.Cli.KeygenXeddsaSign
