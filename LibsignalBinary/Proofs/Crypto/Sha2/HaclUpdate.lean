/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclPure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Sha2.Sha256RoundDefs
import ProofLib.Arm64.V5
import GeneratedLean.VDec.Sha2V5HaclSha256UpdateDecomp
meta import Lean
meta import ProofLib.Arm64.V5
meta import LibsignalBinary.Proofs.Crypto.Sha2.Sha256RoundDefs

/-!
# Verification of `libcrux_sha2::hacl::sha256_update` (`LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdate`)

Verifies the 2,074-instruction SHA-256 block-compression function
`_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_update` in `GeneratedLean.CryptoAtoms` against
`sha256CompressState` via ProofLib V5 (`ProofLib.Arm64.V5`, `LibsignalBinary`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdate

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec AbiCallOk
  CodeAtomLoaded emp ptsTo ptsToU32 ptsToU64 ptsToUninit Entails sepConj sepConj_assoc)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.HMAC (ShaState)
open LibsignalBinary.Generated.Crypto (rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (
  sha256CompressState sha256CompressState_toList)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclPure (
  shaStateBytes ptsTo_shaStateBytes_eq_cells32)
open LibsignalBinary.Proofs.Crypto.Sha2.Sha256RoundDefs (
  sha256W sha256T1 sha256T2 sha256A sha256E sha256A_0 sha256A_1 sha256A_2 sha256A_3
  sha256E_0 sha256E_1 sha256E_2 sha256E_3 sha256CompressBlock_eq_sha256AE
  sha256W_init_off haclW_step1 haclW_step2 haclW_step3
  haclT1_eq1 haclT1_eq2 haclT1_eq3 haclT1_eq4 haclT2_eq1 haclT2_eq2
  sha256E_from_t1 sha256A_from_t1_t2' sha256Final4
  haclFinal0 haclFinal1 haclFinal2 haclFinal3 haclFinal4 haclFinal5 haclFinal6 haclFinal7
  trunc32_zext64)
open ProofLib.V4 (Val Op AllocaId VarId envGet bvBswap wpOps wpBlockTerm)
open ProofLib.Arm64.V4 (arm64V4Arch Arm64EnvCtx aapcs64CallConv isLiveAtomOffset
  AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers)
open ProofLib.Arm64.V5 (abiCallOk_of_midFn_ext matchGprList)
open GeneratedLean.VDec.Sha2V5HaclSha256UpdateDecomp (
  sha2HaclSha256Update_ccTable sha2HaclSha256Update_hints
  sha2HaclSha256Update_l1 sha2HaclSha256Update_atom_ok)

public section

/-- Mangled symbol name for `libcrux_sha2::hacl::sha256_update`. -/
@[expose] def haclSha256UpdateSym : String :=
  "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_update"

/-- `AbiSpec` for `libcrux_sha2::hacl::sha256_update(block: &[u8], hash: &mut [u32])`:
compresses `bs.take 64` (`64 ≤ bs.length`) into the 8-word little-endian state `st` at `stA`
(`8 ≤ rb.x3.toNat`), using 160 bytes of stack. -/
@[expose] def haclSha256UpdateSpec (blkA : BitVec 64) (dqBlk : Dfrac) (bs : List (BitVec 8))
    (stA : BitVec 64) (st : ShaState) : AbiSpec where
  stackNeed := 160
  pre := fun rb =>
    ⌜rb.x0 = blkA ∧ rb.x1.toNat = bs.length ∧ 64 ≤ bs.length ∧
      blkA.toNat + bs.length ≤ 2 ^ 64 ∧
      rb.x2 = stA ∧ 8 ≤ rb.x3.toNat ∧ stA.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo blkA dqBlk bs ∗
    ptsTo stA .full (shaStateBytes st)
  post := fun _ _ =>
    ptsTo blkA dqBlk bs ∗
    ptsTo stA .full (shaStateBytes (sha256CompressState st (bs.take 64)))

@[simp] theorem haclSha256UpdateSpec_frameX16 (blkA : BitVec 64) (dqBlk : Dfrac)
    (bs : List (BitVec 8)) (stA : BitVec 64) (st : ShaState) :
    (haclSha256UpdateSpec blkA dqBlk bs stA st).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem haclSha256UpdateSpec_frameX30 (blkA : BitVec 64) (dqBlk : Dfrac)
    (bs : List (BitVec 8)) (stA : BitVec 64) (st : ShaState) :
    (haclSha256UpdateSpec blkA dqBlk bs stA st).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end

/-! ## 1. Bit-Vector, Memory-Cell, & V5 `wpOps` Helpers -/

private theorem bv64_add_const_fold (x a b c : BitVec 64) (h : (a + b == c) = true) :
    (x + a) + b = x + c := by rw [BitVec.add_assoc, LawfulBEq.eq_of_beq h]

private theorem bv64_add_const_zero (x a b : BitVec 64) (h : (a + b == 0#64) = true) :
    (x + a) + b = x := by rw [BitVec.add_assoc, LawfulBEq.eq_of_beq h, BitVec.add_zero]

private theorem bv32_and_eq (a b c : BitVec 32) (h : (a &&& b == c) = true) : a &&& b = c :=
  LawfulBEq.eq_of_beq h

private theorem bv32_or_eq (a b c : BitVec 32) (h : (a ||| b == c) = true) : a ||| b = c :=
  LawfulBEq.eq_of_beq h

private theorem rotateRight_eq_extr32 (x : BitVec 32) (r : Nat) (hr : r < 32) :
    x.rotateRight r = BitVec.setWidth 32 ((x ++ x) >>> r) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, Nat.mod_eq_of_lt hr, hi, decide_true, Bool.true_and]
  by_cases hlt : i < 32 - r
  · simp [hlt, show r + i < 32 by omega]
  · simp only [hlt, ite_false, show ¬(r + i < 32) by omega]
    congr 1; omega

private theorem bvBswap_w32_eq_rev32 (x : BitVec 32) :
    bvBswap .w32 x = (Arm64.rev32_64 (x.zeroExtend 64)).truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [bvBswap, Arm64.rev32_64, BitVec.truncate, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    hi, decide_true, Bool.true_and]
  have hi32 : i < 32 := hi
  by_cases h1 : i < 8
  · simp [h1, show 24 + i < 64 by omega]
  · by_cases h2 : i - 8 < 8
    · simp [h1, h2, show 16 + (i - 8) < 64 by omega]
    · by_cases h3 : i - 8 - 8 < 8
      · simp [h1, h2, h3, show 8 + (i - 8 - 8) < 64 by omega]
      · simp [h1, h2, h3, show i - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 < 64 by omega]

private theorem bvBswap_w32_sha256W_init_off (block : List (BitVec 8)) (off i : Nat)
    (hblock : block.length = 64) (hi : i < 16) (hoff : 4 * i = off) :
    bvBswap .w32 (word32OfBytesLE block off) = sha256W block i :=
  (bvBswap_w32_eq_rev32 _).trans (sha256W_init_off block off i hblock hi hoff)

private theorem ptsTo_drop_split4 (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off : Nat) (h : off + 4 ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo (addr + BitVec.ofNat 64 off) dq (bs.drop off) =
      (ptsToU32 (addr + BitVec.ofNat 64 off) dq (word32OfBytesLE bs off) ∗
       ptsTo (addr + BitVec.ofNat 64 (off + 4)) dq (bs.drop (off + 4))) := by
  have htake : (bs.drop off).take 4 ++ bs.drop (off + 4) = bs.drop off := by
    rw [show bs.drop (off + 4) = (bs.drop off).drop 4 by rw [List.drop_drop, Nat.add_comm]]
    exact List.take_append_drop 4 (bs.drop off)
  have htlen : ((bs.drop off).take 4).length = 4 := by rw [List.length_take, List.length_drop]; omega
  conv_lhs => rw [← htake]
  rw [AtomSep.ptsTo_append (by rw [htlen, List.length_drop]; omega), htlen,
      ← AtomSep.Pure.leBytes32_word32OfBytesLE h, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

private theorem ptsTo_block64_eq_cells32 (a : BitVec 64) (dq : Dfrac) (b : List (BitVec 8))
    (hlen : b.length = 64) :
    ptsTo a dq b =
      (ptsToU32 a dq (word32OfBytesLE b 0) ∗ ptsToU32 (a + 4#64) dq (word32OfBytesLE b 4) ∗
       ptsToU32 (a + 8#64) dq (word32OfBytesLE b 8) ∗ ptsToU32 (a + 12#64) dq (word32OfBytesLE b 12) ∗
       ptsToU32 (a + 16#64) dq (word32OfBytesLE b 16) ∗ ptsToU32 (a + 20#64) dq (word32OfBytesLE b 20) ∗
       ptsToU32 (a + 24#64) dq (word32OfBytesLE b 24) ∗ ptsToU32 (a + 28#64) dq (word32OfBytesLE b 28) ∗
       ptsToU32 (a + 32#64) dq (word32OfBytesLE b 32) ∗ ptsToU32 (a + 36#64) dq (word32OfBytesLE b 36) ∗
       ptsToU32 (a + 40#64) dq (word32OfBytesLE b 40) ∗ ptsToU32 (a + 44#64) dq (word32OfBytesLE b 44) ∗
       ptsToU32 (a + 48#64) dq (word32OfBytesLE b 48) ∗ ptsToU32 (a + 52#64) dq (word32OfBytesLE b 52) ∗
       ptsToU32 (a + 56#64) dq (word32OfBytesLE b 56) ∗ ptsToU32 (a + 60#64) dq (word32OfBytesLE b 60)) := by
  have h0 : ptsTo a dq b = ptsTo (a + BitVec.ofNat 64 0) dq (b.drop 0) := by simp [BitVec.add_zero]
  rw [h0]; iterate 16 (rw [ptsTo_drop_split4 a dq b _ (by omega) (by omega)])
  rw [show b.drop 64 = [] by rw [List.drop_eq_nil_iff]; omega,
      AtomSep.ptsTo_nil, AtomSep.sepConj_emp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

private theorem v5_wpOps_load32_u32
    {prog : ProofLib.Core.V5.MidProg} {ext : Arm64EnvCtx} {cfg : arm64V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {aIdx : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {a : BitVec 64} {dq : Dfrac} {v : BitVec 32}
    (hPull : P = ptsToU32 a dq v ∗ F)
    (hAddr : (envGet env aIdx).as64 = a)
    (hCont : P ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit)
      .erased ext cfg ab onExit rest (.int .w32 v :: env) k) :
    P ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit)
      .erased ext cfg ab onExit (.load .w32 aIdx :: rest) env k :=
  ProofLib.Core.V5.wpOps_load_ptsTo_pulled_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit) (w := .w32)
    (a := a) (dq := dq) (bs := leBytes32 v) hPull hAddr rfl
    (by rw [ProofLib.V4.Tactics.val_decodeLE_w32]; exact hCont)

private theorem v5_wpOps_load64_u64
    {prog : ProofLib.Core.V5.MidProg} {ext : Arm64EnvCtx} {cfg : arm64V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {aIdx : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {a : BitVec 64} {dq : Dfrac} {v : BitVec 64}
    (hPull : P = ptsToU64 a dq v ∗ F)
    (hAddr : (envGet env aIdx).as64 = a)
    (hCont : P ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit)
      .erased ext cfg ab onExit rest (.int .w64 v :: env) k) :
    P ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit)
      .erased ext cfg ab onExit (.load .w64 aIdx :: rest) env k :=
  ProofLib.Core.V5.wpOps_load_ptsTo_pulled_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit) (w := .w64)
    (a := a) (dq := dq) (bs := leBytes64 v) hPull hAddr rfl
    (by rw [ProofLib.V4.Tactics.val_decodeLE_w64]; exact hCont)

private theorem v5_wpOps_store32_u32
    {prog : ProofLib.Core.V5.MidProg} {ext : Arm64EnvCtx} {cfg : arm64V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {aIdx vIdx : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {a : BitVec 64} {oldV newV : BitVec 32}
    (hPull : P = ptsToU32 a .full oldV ∗ F)
    (hAddr : (envGet env aIdx).as64 = a)
    (hVal : envGet env vIdx = .int .w32 newV)
    (hCont : (ptsToU32 a .full newV ∗ F) ⊢
      wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit)
        .erased ext cfg ab onExit rest env k) :
    P ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit)
      .erased ext cfg ab onExit (.store .w32 aIdx vIdx :: rest) env k :=
  ProofLib.Core.V5.wpOps_store_full_pulled_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit) (w := .w32)
    (a := a) (oldBs := leBytes32 oldV) (v := .int .w32 newV) hPull hAddr hVal rfl
    (by rw [ProofLib.V4.Tactics.val_encodeLE_w32]; exact hCont)

private theorem v5_wpOps_store32_uninit
    {prog : ProofLib.Core.V5.MidProg} {ext : Arm64EnvCtx} {cfg : arm64V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {aIdx vIdx : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {a : BitVec 64} {newV : BitVec 32}
    (hPull : P = ptsToUninit a 4 ∗ F)
    (hAddr : (envGet env aIdx).as64 = a)
    (hVal : envGet env vIdx = .int .w32 newV)
    (hCont : (ptsToU32 a .full newV ∗ F) ⊢
      wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit)
        .erased ext cfg ab onExit rest env k) :
    P ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit)
      .erased ext cfg ab onExit (.store .w32 aIdx vIdx :: rest) env k :=
  ProofLib.Core.V5.wpOps_store_uninit_exact_pulled_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit) (w := .w32)
    (a := a) (v := .int .w32 newV) hPull hAddr hVal
    (by rw [ProofLib.V4.Tactics.val_encodeLE_w32]; exact hCont)

private theorem v5_wpOps_store64_uninit
    {prog : ProofLib.Core.V5.MidProg} {ext : Arm64EnvCtx} {cfg : arm64V4Arch.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {aIdx vIdx : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {a : BitVec 64} {newV : BitVec 64}
    (hPull : P = ptsToUninit a 8 ∗ F)
    (hAddr : (envGet env aIdx).as64 = a)
    (hVal : envGet env vIdx = .int .w64 newV)
    (hCont : (ptsToU64 a .full newV ∗ F) ⊢
      wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit)
        .erased ext cfg ab onExit rest env k) :
    P ⊢ wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit)
      .erased ext cfg ab onExit (.store .w64 aIdx vIdx :: rest) env k :=
  ProofLib.Core.V5.wpOps_store_uninit_exact_pulled_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit) (w := .w64)
    (a := a) (v := .int .w64 newV) hPull hAddr hVal
    (by rw [ProofLib.V4.Tactics.val_encodeLE_w64]; exact hCont)

private theorem envGet_succ8 (v0 v1 v2 v3 v4 v5 v6 v7 : Val) (env : List Val) (n : Nat) :
    envGet (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: env) (n + 8) = envGet env n := rfl

/-! ## 2. V5 SHA-256 Meta Stepper & Folder -/

open Lean Meta Elab Tactic

private meta partial def getNat? (e : Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | e => if e.isConstOf ``Nat.zero then some 0
    else if e.isAppOfArity ``Nat.succ 1 then (getNat? e.appArg!).map (· + 1)
    else if e.isAppOfArity ``OfNat.ofNat 3 then getNat? (e.getArg! 1) else none

private meta def getBvLit? (w : Nat) (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if (e.isAppOfArity ``BitVec.ofNat 2 && getNat? (e.getArg! 0) == some w) || e.isAppOfArity ``OfNat.ofNat 3 then
    (getNat? (e.getArg! 1)).map (· % (2 ^ w)) else none

private meta def mkBv (w n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
private meta def mkRefl (ty e : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) ty e
private meta def mkTrueRefl : Expr := mkRefl (mkConst ``Bool) (mkConst ``Bool.true)
private meta def valTy : Expr := mkConst ``ProofLib.V4.Val
private meta def mkSep (a b : Expr) : Expr := mkApp2 (mkConst ``AtomSep.sepConj) a b
private meta def mkValCons (v env : Expr) : Expr := mkApp3 (mkConst ``List.cons [0]) valTy v env

private meta partial def collectAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``AtomSep.sepConj 2 then collectAtoms (e.getArg! 1) (collectAtoms (e.getArg! 0) acc)
  else if e.isConstOf ``AtomSep.emp then acc else acc.push e

private meta def splitAddr (e : Expr) : Expr × Nat :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``HAdd.hAdd 6 then
    match getBvLit? 64 (e.getArg! 5) with | some k => (e.getArg! 4, k) | none => (e, 0)
  else (e, 0)

private meta def mkAddC64 (base : Expr) (off : Nat) : MetaM Expr :=
  if off == 0 then return base else mkAppM ``HAdd.hAdd #[base, mkBv 64 off]

private meta def tryLemEq (lem : Name) (lhsTarget : Expr) : MetaM (Option (Expr × Expr)) := do
  let info ← getConstInfo lem; let lvls := info.levelParams.map fun _ => Level.zero
  let (mvars, _, body) ← forallMetaTelescopeReducing (info.instantiateTypeLevelParams lvls)
  let some (_, lhs, rhs) := body.eq? | return none
  let saved ← saveState
  if !(← withReducible (isDefEq lhs lhsTarget)) then restoreState saved; return none
  let stripOpt (e : Expr) := let e := e.cleanupAnnotations; if e.isAppOfArity ``optParam 2 then e.getArg! 0 else e
  for mv in mvars do
    if !(← mv.mvarId!.isAssigned) then
      let mvTy := stripOpt (← instantiateMVars (← mv.mvarId!.getType))
      if let some (_, a, b) := mvTy.eq? then
        let ac := a.cleanupAnnotations; let bc := b.cleanupAnnotations
        if ac.isAppOfArity ``HSub.hSub 6 && (ac.getArg! 4).cleanupAnnotations.isMVar then
          if let (some k1, some k2) := (getNat? (ac.getArg! 5), getNat? bc) then
            (ac.getArg! 4).cleanupAnnotations.mvarId!.assign (mkNatLit (k2 + k1))
        else if ac.isAppOfArity ``HAdd.hAdd 6 && bc.isMVar then
          if let (some k1, some k2) := (getNat? (ac.getArg! 4), getNat? (ac.getArg! 5)) then
            bc.mvarId!.assign (mkNatLit (k1 + k2))
        let a' ← instantiateMVars a; let b' ← instantiateMVars b
        if ← isDefEq a' b' then mv.mvarId!.assign (← mkEqRefl (← instantiateMVars a'))
        else try mv.mvarId!.assign (← mkDecideProof (← instantiateMVars mvTy))
          catch _ => restoreState saved; return none
  for mv in mvars do
    if !(← mv.mvarId!.isAssigned) then
      let mvTy := stripOpt (← instantiateMVars (← mv.mvarId!.getType))
      if ← isProp mvTy then
        try mv.mvarId!.assign (← mkDecideProof mvTy) catch _ => restoreState saved; return none
      else restoreState saved; return none
  return some (← instantiateMVars rhs, mkAppN (mkConst lem lvls) (← mvars.mapM instantiateMVars))

private meta def tryFoldAdd32 (a b sumE : Expr) : MetaM (Option (Expr × Expr)) := do
  let ac := a.cleanupAnnotations; let bc := b.cleanupAnnotations
  let isRot (e : Expr) (n : Nat) := let e := e.cleanupAnnotations; e.isAppOfArity ``BitVec.rotateRight 3 && getNat? (e.getArg! 2) == some n
  let cands : Array Name :=
    if ac.isAppOfArity ``sha256T1 6 then #[``sha256E_from_t1, ``haclFinal4]
    else if ac.isAppOfArity ``sha256T2 3 then #[``sha256A_from_t1_t2']
    else if ac.isAppOfArity ``sha256A 3 then #[``haclFinal0, ``haclFinal1, ``haclFinal2, ``haclFinal3]
    else if ac.isAppOfArity ``sha256E 3 then #[``haclFinal5, ``haclFinal6, ``haclFinal7]
    else if bc.isAppOfArity ``sha256T1 6 then #[``sha256Final4]
    else if ac.isAppOfArity ``HXor.hXor 6 && isRot (ac.getArg! 5) 2 then #[``haclT2_eq2]
    else if bc.isAppOfArity ``HXor.hXor 6 then
      let br := bc.getArg! 5
      if isRot br 17 then #[``haclW_step1, ``haclW_step2, ``haclW_step3]
      else if isRot br 6 then #[``haclT1_eq1, ``haclT1_eq2, ``haclT1_eq3, ``haclT1_eq4]
      else if isRot br 2 then #[``haclT2_eq1] else #[]
    else #[]
  for lem in cands do if let some res ← tryLemEq lem sumE then return some res
  return none

private meta def postFoldVal (valE hblock : Expr) : MetaM (Option (Expr × Expr)) := do
  let vc := valE.cleanupAnnotations
  if !vc.isAppOfArity ``ProofLib.V4.Val.int 2 then return none
  let wE := (vc.getArg! 0).cleanupAnnotations
  let x := (vc.getArg! 1).cleanupAnnotations
  let mkInt (w e : Expr) := mkApp2 (mkConst ``ProofLib.V4.Val.int) w e
  let mkIntCongr (w h : Expr) := mkAppM ``congrArg #[mkApp (mkConst ``ProofLib.V4.Val.int) w, h]
  if wE.isConstOf ``ProofLib.V4.W.w32 then
    -- 1. `trunc .w64 .w32 (zext .w32 .w64 y)` -> `y`
    if x.isAppOfArity ``BitVec.truncate 3 then
      let inner := (x.getArg! 2).cleanupAnnotations
      if inner.isAppOfArity ``BitVec.zeroExtend 3 && getNat? (inner.getArg! 0) == some 32 then
        let y := inner.getArg! 2
        return some (mkInt wE y, ← mkIntCongr wE (mkApp (mkConst ``trunc32_zext64) y))
    -- 2. `0#32 ||| y` -> `y`, `c1 ||| c2` -> const
    if x.isAppOfArity ``HOr.hOr 6 then
      let a := x.getArg! 4; let b := x.getArg! 5
      match getBvLit? 32 a, getBvLit? 32 b with
      | some 0, _ =>
          return some (mkInt wE b, ← mkIntCongr wE (← mkAppOptM ``BitVec.zero_or #[mkNatLit 32, b]))
      | _, some 0 =>
          return some (mkInt wE a, ← mkIntCongr wE (← mkAppOptM ``BitVec.or_zero #[mkNatLit 32, a]))
      | some na, some nb =>
          let r := mkBv 32 (na ||| nb)
          return some (mkInt wE r, ← mkIntCongr wE (mkApp4 (mkConst ``bv32_or_eq) a b r mkTrueRefl))
      | _, _ => pure ()
    -- 3. `c1 &&& c2` -> const
    if x.isAppOfArity ``HAnd.hAnd 6 then
      let a := x.getArg! 4; let b := x.getArg! 5
      match getBvLit? 32 a, getBvLit? 32 b with
      | some na, some nb =>
          let r := mkBv 32 (na &&& nb)
          return some (mkInt wE r, ← mkIntCongr wE (mkApp4 (mkConst ``bv32_and_eq) a b r mkTrueRefl))
      | _, _ => pure ()
    -- 4. `ror` for extr amounts `{11, 13, 18, 19}` -> `setWidth 32 ((a ++ a) >>> r)`
    if x.isAppOfArity ``BitVec.rotateRight 3 then
      if let some n := getNat? (x.getArg! 2) then
        if n == 11 || n == 13 || n == 18 || n == 19 then
          let a := x.getArg! 1
          let nE := mkNatLit n
          let res := mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit 64) (mkNatLit 32)
            (← mkAppM ``HShiftRight.hShiftRight #[← mkAppM ``HAppend.hAppend #[a, a], nE])
          let hLt ← mkDecideProof (← mkAppM ``LT.lt #[nE, mkNatLit 32])
          let hEq := mkApp3 (mkConst ``rotateRight_eq_extr32) a nE hLt
          return some (mkInt wE res, ← mkIntCongr wE hEq)
    -- 5. `bswap .w32 (word32OfBytesLE blk off)` -> `sha256W blk (off / 4)`
    if x.isAppOfArity ``ProofLib.V4.bvBswap 2 then
      let inner := (x.getArg! 1).cleanupAnnotations
      if inner.isAppOfArity ``AsmCore.word32OfBytesLE 2 then
        let blk := inner.getArg! 0
        let off := (getNat? (inner.getArg! 1)).getD 0
        let idx := off / 4
        let hLt ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit idx, mkNatLit 16])
        let hEq := mkApp6 (mkConst ``bvBswap_w32_sha256W_init_off) blk (mkNatLit off) (mkNatLit idx)
          hblock hLt (mkRefl (mkConst ``Nat) (mkNatLit off))
        return some (mkInt wE (mkApp2 (mkConst ``sha256W) blk (mkNatLit idx)), ← mkIntCongr wE hEq)
    -- 6. `add .w32` -> fold `sha256W`, `sha256T1`, `sha256T2`, `sha256A`, `sha256E`, `haclFinal*`
    if x.isAppOfArity ``HAdd.hAdd 6 then
      if let some (rhs, hEq) ← tryFoldAdd32 (x.getArg! 4) (x.getArg! 5) x then
        return some (mkInt wE rhs, ← mkIntCongr wE hEq)
  else if wE.isConstOf ``ProofLib.V4.W.w64 then
    -- Fold `(base + ka) + kb` -> `base + kc` (including negative two's-complement offsets)
    if x.isAppOfArity ``HAdd.hAdd 6 then
      if let some kb := getBvLit? 64 (x.getArg! 5) then
        let (base, ka) := splitAddr (x.getArg! 4)
        let kc := (ka + kb) % (2 ^ 64)
        if ka == 0 && kb == 0 then
          let hEq ← mkAppOptM ``BitVec.add_zero #[mkNatLit 64, base]
          return some (mkInt wE base, ← mkIntCongr wE hEq)
        else if ka != 0 then
          if kc == 0 then
            let hEq := mkApp4 (mkConst ``bv64_add_const_zero) base (mkBv 64 ka) (x.getArg! 5) mkTrueRefl
            return some (mkInt wE base, ← mkIntCongr wE hEq)
          else
            let hEq := mkApp5 (mkConst ``bv64_add_const_fold) base (mkBv 64 ka) (x.getArg! 5) (mkBv 64 kc) mkTrueRefl
            return some (mkInt wE (← mkAddC64 base kc), ← mkIntCongr wE hEq)
  return none

private meta def findAtom (atoms : Array Expr) (head : Name) (arity : Nat)
    (target : Expr) (extra? : Option Nat := none) : MetaM (Option Expr) := do
  for a in atoms do
    let ac := a.cleanupAnnotations
    if ac.isAppOfArity head arity && extra?.all (getNat? (ac.getArg! 1) == some ·) then
      if ← withReducible (isDefEq (ac.getArg! 0) target) then return some a
  return none

private meta def pull1Eq (P a : Expr) : MetaM (Expr × Expr) := do
  let res ← AtomSep.pullAtomsToFront P a (dupPersistent := false)
  return (res.frameExpr, res.eqProof)

private meta partial def evalEnvGetFast (envExpr idxExpr : Expr) : MetaM (Expr × Expr) := do
  let some idx := getNat? idxExpr | return ← ProofLib.Core.V5.evalEnvGetPf envExpr idxExpr 1024
  let rec go (e : Expr) (i : Nat) : MetaM (Option (Expr × Expr)) := do
    let e := e.cleanupAnnotations
    if !e.isAppOfArity ``List.cons 3 then return none
    if i == 0 then
      return some (e.getArg! 1, mkApp2 (mkConst ``ProofLib.Core.V5.envGet_zero) (e.getArg! 1) (e.getArg! 2))
    if i >= 8 then
      let mut cur := e
      let mut vs : Array Expr := #[]
      for _ in [0:8] do
        let c := cur.cleanupAnnotations
        if c.isAppOfArity ``List.cons 3 then
          vs := vs.push (c.getArg! 1); cur := c.getArg! 2
        else break
      if vs.size == 8 then
        let i' := i - 8
        let some (res, pf) ← go cur i' | return none
        let step := mkAppN (mkConst ``envGet_succ8) (vs.push cur |>.push (mkNatLit i'))
        let curRaw := mkApp2 (mkConst ``ProofLib.V4.envGet) e (mkNatLit i)
        let mid := mkApp2 (mkConst ``ProofLib.V4.envGet) cur (mkNatLit i')
        return some (res, mkApp6 (mkConst ``Eq.trans [1]) valTy curRaw mid res step pf)
    let i' := i - 1
    let some (res, pf) ← go (e.getArg! 2) i' | return none
    let step := mkApp3 (mkConst ``ProofLib.Core.V5.envGet_succ) (e.getArg! 1) (e.getArg! 2) (mkNatLit i')
    let curRaw := mkApp2 (mkConst ``ProofLib.V4.envGet) e (mkNatLit i)
    let mid := mkApp2 (mkConst ``ProofLib.V4.envGet) (e.getArg! 2) (mkNatLit i')
    return some (res, mkApp6 (mkConst ``Eq.trans [1]) valTy curRaw mid res step pf)
  match ← go envExpr idx with
  | some r => return r
  | none => ProofLib.Core.V5.evalEnvGetPf envExpr idxExpr 1024

private meta partial def evalEnvGetListFast (envExpr argVarsExpr : Expr) : MetaM (Expr × Expr) := do
  let mut vs := argVarsExpr.cleanupAnnotations
  while vs.isLet do vs := (vs.letBody!.instantiate1 vs.letValue!).cleanupAnnotations
  if vs.isAppOfArity ``List.nil 1 then
    return (mkApp (mkConst ``List.nil [0]) valTy, mkApp (mkConst ``ProofLib.Core.V5.envGetList_nil) envExpr)
  if vs.isAppOfArity ``List.cons 3 then
    let v := vs.getArg! 1; let tl := vs.getArg! 2
    let (vVal, vPf) ← evalEnvGetFast envExpr v
    let (restVals, restPf) ← evalEnvGetListFast envExpr tl
    let consVal := mkApp3 (mkConst ``List.cons [0]) valTy vVal restVals
    let pf := mkApp7 (mkConst ``ProofLib.Core.V5.envGetList_cons_eq) envExpr v tl vVal restVals vPf restPf
    return (consVal, pf)
  ProofLib.Core.V5.evalEnvGetListPf envExpr argVarsExpr 1024

private meta def stepV5Pure (arch envCtx cfg ab onExit pop argVars rest env P k hblock : Expr)
    (g : MVarId) : TacticM Unit := do
  let (argValsList, hGetList) ← evalEnvGetListFast env argVars
  let (argElems, _) ← ProofLib.Core.V5.unpackListPrefix argValsList
  let symAddr := mkApp3 (mkConst ``ProofLib.V4.V4Arch.symAddr) (mkConst ``AtomSep.SepProp) arch envCtx
  let tlsBase := mkApp3 (mkConst ``ProofLib.V4.V4Arch.tlsBase) (mkConst ``AtomSep.SepProp) arch cfg
  let (val0, hEval0) ← ProofLib.Core.V5.evalCorePureOpSafe symAddr ab tlsBase pop argElems
  let evalFn := mkApp4 (mkConst ``ProofLib.V4.evalCorePureOp) symAddr ab tlsBase pop
  let valListTy := mkApp (mkConst ``List [0]) valTy
  let hCongr := mkApp6 (mkConst ``congrArg [1, 1]) valListTy valTy
    (mkApp2 (mkConst ``ProofLib.V4.envGetList) env argVars) argValsList evalFn hGetList
  let hEval1 := mkApp6 (mkConst ``Eq.trans [1]) valTy
    (mkApp evalFn (mkApp2 (mkConst ``ProofLib.V4.envGetList) env argVars))
    (mkApp evalFn argValsList) val0 hCongr hEval0
  let (val, hEval) ← match ← postFoldVal val0 hblock with
    | some (val', hFold) =>
        pure (val', mkApp6 (mkConst ``Eq.trans [1]) valTy
          (mkApp evalFn (mkApp2 (mkConst ``ProofLib.V4.envGetList) env argVars)) val0 val' hEval1 hFold)
    | none => pure (val0, hEval1)
  let rhs' := mkApp10 (mkConst ``ProofLib.V4.wpOps) (mkConst ``AtomSep.SepProp) arch
    (mkConst ``ProofLib.V4.LeakModel.erased) envCtx cfg ab onExit rest (mkValCons val env) k
  let next ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``AtomSep.Entails) P rhs')
  let pf := mkAppN (mkConst ``ProofLib.V4.Tactics.wpOps_pure_erased_step_val)
    #[mkConst ``AtomSep.SepProp, arch, envCtx, cfg, ab, onExit, pop, argVars,
      rest, env, val, k, P, hEval, next]
  g.assign pf
  setGoals [next.mvarId!]

private meta def stepV5Mem (arch envCtx cfg ab onExit op rest env P k : Expr)
    (g : MVarId) : TacticM Unit := do
  let op := op.cleanupAnnotations
  let atoms := collectAtoms P
  let archW ← whnfR arch
  let prog := archW.getArg! 3
  let commit (newEnv newP : Expr) (mkPrf : Expr → MetaM Expr) : TacticM Unit := do
    let rhs' := mkApp10 (mkConst ``ProofLib.V4.wpOps) (mkConst ``AtomSep.SepProp) arch
      (mkConst ``ProofLib.V4.LeakModel.erased) envCtx cfg ab onExit rest newEnv k
    let next ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``AtomSep.Entails) newP rhs')
    g.assign (← mkPrf next); setGoals [next.mvarId!]
  let mkU32 (addr v : Expr) := mkApp3 (mkConst ``AtomSep.ptsToU32) addr (mkConst ``AtomSep.Dfrac.full) v
  let mkU64 (addr v : Expr) := mkApp3 (mkConst ``AtomSep.ptsToU64) addr (mkConst ``AtomSep.Dfrac.full) v
  if op.isAppOfArity ``ProofLib.V4.Op.load 2 then
    let w := (op.getArg! 0).cleanupAnnotations; let aIdxE := op.getArg! 1
    let (addrVal, hGetA) ← evalEnvGetFast env aIdxE
    let target := (addrVal.cleanupAnnotations).getArg! 1
    let hAddr ← mkEqTrans (← mkAppM ``congrArg #[mkConst ``ProofLib.V4.Val.as64, hGetA])
      (mkApp (mkConst ``ProofLib.Core.V5.val_as64_int) target)
    if w.isConstOf ``ProofLib.V4.MemW.w32 then
      let some a ← findAtom atoms ``AtomSep.ptsToU32 3 target | throwError "v5_hacl: load32 @ {target}"
      let (r, hPull) ← pull1Eq P a
      let v := a.getArg! 2
      commit (mkValCons (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w32) v) env) P
        fun next => pure (mkAppN (mkConst ``v5_wpOps_load32_u32)
          #[prog, envCtx, cfg, ab, onExit, aIdxE, rest, env, k, P, r,
            a.getArg! 0, a.getArg! 1, v, hPull, hAddr, next])
    else if w.isConstOf ``ProofLib.V4.MemW.w64 then
      let some a ← findAtom atoms ``AtomSep.ptsToU64 3 target | throwError "v5_hacl: load64 @ {target}"
      let (r, hPull) ← pull1Eq P a
      let v := a.getArg! 2
      commit (mkValCons (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w64) v) env) P
        fun next => pure (mkAppN (mkConst ``v5_wpOps_load64_u64)
          #[prog, envCtx, cfg, ab, onExit, aIdxE, rest, env, k, P, r,
            a.getArg! 0, a.getArg! 1, v, hPull, hAddr, next])
    else throwError "v5_hacl: unhandled load width {w}"
  else if op.isAppOfArity ``ProofLib.V4.Op.store 3 then
    let w := (op.getArg! 0).cleanupAnnotations; let aIdxE := op.getArg! 1; let vIdxE := op.getArg! 2
    let (addrVal, hGetA) ← evalEnvGetFast env aIdxE
    let target := (addrVal.cleanupAnnotations).getArg! 1
    let hAddr ← mkEqTrans (← mkAppM ``congrArg #[mkConst ``ProofLib.V4.Val.as64, hGetA])
      (mkApp (mkConst ``ProofLib.Core.V5.val_as64_int) target)
    let (valE, hVal) ← evalEnvGetFast env vIdxE
    let valPayload := (valE.cleanupAnnotations).getArg! 1
    if w.isConstOf ``ProofLib.V4.MemW.w32 then
      if let some a ← findAtom atoms ``AtomSep.ptsToU32 3 target then
        let (r, hPull) ← pull1Eq P a
        commit env (mkSep (mkU32 (a.getArg! 0) valPayload) r)
          fun next => pure (mkAppN (mkConst ``v5_wpOps_store32_u32)
            #[prog, envCtx, cfg, ab, onExit, aIdxE, vIdxE, rest, env, k, P, r,
              a.getArg! 0, a.getArg! 2, valPayload, hPull, hAddr, hVal, next])
      else if let some a ← findAtom atoms ``AtomSep.ptsToUninit 2 target (some 4) then
        let (r, hPull) ← pull1Eq P a
        commit env (mkSep (mkU32 (a.getArg! 0) valPayload) r)
          fun next => pure (mkAppN (mkConst ``v5_wpOps_store32_uninit)
            #[prog, envCtx, cfg, ab, onExit, aIdxE, vIdxE, rest, env, k, P, r,
              a.getArg! 0, valPayload, hPull, hAddr, hVal, next])
      else throwError "v5_hacl: store32 @ {target}"
    else if w.isConstOf ``ProofLib.V4.MemW.w64 then
      if let some a ← findAtom atoms ``AtomSep.ptsToUninit 2 target (some 8) then
        let (r, hPull) ← pull1Eq P a
        commit env (mkSep (mkU64 (a.getArg! 0) valPayload) r)
          fun next => pure (mkAppN (mkConst ``v5_wpOps_store64_uninit)
            #[prog, envCtx, cfg, ab, onExit, aIdxE, vIdxE, rest, env, k, P, r,
              a.getArg! 0, valPayload, hPull, hAddr, hVal, next])
      else throwError "v5_hacl: store64 @ {target} val {valPayload}"
    else throwError "v5_hacl: unhandled store width {w}"
  else throwError "v5_hacl: unhandled op {op}"

private meta def v5HaclRunCore (hb : Ident) : TacticM Unit := withMainContext do
  let hblock ← getFVarFromUserName hb.getId
  let origGoal ← getMainGoal
  let origTy ← instantiateMVars (← origGoal.getType)
  let mut chunkOuter : MVarId := origGoal
  let mut chunkInner ← mkFreshExprSyntheticOpaqueMVar origTy
  let mut opsInChunk : Nat := 0
  setGoals [chunkInner.mvarId!]
  for _ in [0:15000] do
    if opsInChunk >= 64 then
      let curG ← getMainGoal
      let curTy ← instantiateMVars (← curG.getType)
      let nextOuter ← mkFreshExprSyntheticOpaqueMVar curTy
      let wrapped ← withLocalDeclD `hCont curTy fun fv => do
        curG.assign fv
        let body ← instantiateMVars chunkInner
        return mkApp (← mkLambdaFVars #[fv] body) nextOuter
      chunkOuter.assign wrapped
      chunkOuter := nextOuter.mvarId!
      chunkInner ← mkFreshExprSyntheticOpaqueMVar curTy
      opsInChunk := 0
      setGoals [chunkInner.mvarId!]
    let g ← getMainGoal
    let gTy := (← instantiateMVars (← g.getType)).cleanupAnnotations
    if !gTy.isAppOfArity ``AtomSep.Entails 2 then break
    let P := gTy.getArg! 0
    let rhs := (gTy.getArg! 1).cleanupAnnotations
    if rhs.isAppOfArity ``ProofLib.V4.wpBlockTerm 12 || rhs.isAppOfArity ``ProofLib.V4.wpFnTerm 11 then
      if !(← ProofLib.Core.V5.runProgFastStep true) then break
      opsInChunk := opsInChunk + 1
    else if rhs.isAppOfArity ``ProofLib.V4.wpTerm 10 then
      let termE := (rhs.getArg! 8).cleanupAnnotations
      if termE.isAppOfArity ``ProofLib.V4.Term.br 2 then
        let arch := rhs.getArg! 1; let envCtx := rhs.getArg! 3; let blkId := rhs.getArg! 4
        let jump := rhs.getArg! 5; let post := rhs.getArg! 6; let tailPost := rhs.getArg! 7
        let env := rhs.getArg! 9
        let target := termE.getArg! 0; let args := termE.getArg! 1
        let (vs, hArgs) ← evalEnvGetListFast env args
        let next ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``AtomSep.Entails) P (mkApp2 jump target vs))
        let pf := mkAppN (mkConst ``ProofLib.V4.Tactics.wpTerm_br_erased_eq)
          #[mkConst ``AtomSep.SepProp, arch, envCtx, blkId, target, jump, post, tailPost,
            args, env, vs, P, hArgs, next]
        g.assign pf
        setGoals [next.mvarId!]
        opsInChunk := opsInChunk + 1
      else break
    else if rhs.isAppOfArity ``ProofLib.V4.wpOps 10 then
      let arch := rhs.getArg! 1; let envCtx := rhs.getArg! 3; let cfg := rhs.getArg! 4
      let ab := rhs.getArg! 5; let onExit := rhs.getArg! 6
      let mut ops := (rhs.getArg! 7).cleanupAnnotations
      while ops.isLet do
        ops := (ops.letBody!.instantiate1 ops.letValue!).cleanupAnnotations
      let env := rhs.getArg! 8; let k := rhs.getArg! 9
      if ops.isAppOfArity ``List.nil 1 then
        if !(← ProofLib.Core.V5.runProgFastStep true) then break
        opsInChunk := opsInChunk + 1
      else if ops.isAppOfArity ``List.cons 3 then
        let op := (ops.getArg! 1).cleanupAnnotations; let rest := ops.getArg! 2
        if op.isAppOfArity ``ProofLib.V4.Op.pure 2 then
          stepV5Pure arch envCtx cfg ab onExit (op.getArg! 0) (op.getArg! 1) rest env P k hblock g
        else
          stepV5Mem arch envCtx cfg ab onExit op rest env P k g
        opsInChunk := opsInChunk + 1
      else break
    else break
  let finalG ← getMainGoal
  chunkOuter.assign (← instantiateMVars chunkInner)
  setGoals [finalG]

local syntax (name := v5HaclRunTac) "v5_hacl_run " ident : tactic

@[local tactic v5HaclRunTac]
private meta def evalV5HaclRun : Tactic
  | `(tactic| v5_hacl_run $hb:ident) => v5HaclRunCore hb
  | _ => throwUnsupportedSyntax

/-! ## 3. Public `AbiCallOk` Theorems -/

private theorem haclUpdate_no_live_relocs :
    ∀ r ∈ rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset sha2HaclSha256Update_hints r.offset → False := by
  unfold isLiveAtomOffset
  decide +kernel

private theorem haclUpdate_ccTable_lookup0 :
    sha2HaclSha256Update_ccTable.lookup 0 = some (aapcs64CallConv 4 0 0 0 false) := by
  decide +kernel

private theorem bv64_cmp_ls_false {a : BitVec 64} {k : Nat} (hk : k < a.toNat) (hk64 : k < 2 ^ 64) :
    (!((BitVec.ofNat 64 k).ule a && !(a - BitVec.ofNat 64 k == 0#64))) = false := by
  have h1 : (BitVec.ofNat 64 k).ule a = true := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, decide_eq_true_eq]; omega
  have h2 : (a - BitVec.ofNat 64 k == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at hto
    omega
  simp [h1, h2]

private theorem haclUpdate_pres :
    ∀ l ∈ ProofLib.Arm64.V4.Arm64Loc.aapcs64Preserved,
      l ∈ (aapcs64CallConv 4 0 0 0 false).preservedLocs :=
  fun _ h => h

private theorem haclUpdate_l1_no_tls :
    ProofLib.Arm64.V4.fnUsesTlsBase sha2HaclSha256Update_l1 = false := by
  decide +kernel

private theorem haclUpdate_blk17_ok
    {prog : ProofLib.Core.V5.MidProg} {ext : Arm64EnvCtx} {cfg : arm64V4Arch.CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {a0 a2 : BitVec 64} {dqBlk : Dfrac} {bs : List (BitVec 8)} {st : ShaState}
    (hbs64 : 64 ≤ bs.length) (hbnd_blk0 : a0.toNat + bs.length ≤ 2 ^ 64) :
    ((ptsTo a0 dqBlk bs ∗ ptsTo a2 .full (shaStateBytes st)) ∗
      ⌜(ab 0).toNat + ({ size := 64, align := 16 } : ProofLib.V4.AllocaSlot).size ≤ 2 ^ 64⌝ ∗
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 4 ∗ ptsToUninit (ab 0 + 12#64) 4 ∗
        ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 4 ∗ ptsToUninit (ab 0 + 28#64) 4 ∗
        ptsToUninit (ab 0 + 32#64) 4 ∗ ptsToUninit (ab 0 + 36#64) 4 ∗ ptsToUninit (ab 0 + 40#64) 4 ∗
        ptsToUninit (ab 0 + 44#64) 4 ∗ ptsToUninit (ab 0 + 48#64) 4 ∗ ptsToUninit (ab 0 + 52#64) 4 ∗
        ptsToUninit (ab 0 + 56#64) 4 ∗ ptsToUninit (ab 0 + 60#64) 4) ∗ emp) ⊢
    wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit)
      .erased ext cfg sha2HaclSha256Update_l1 ab
      (fun rets => |==> (ProofLib.Core.V5.midAllocaResAux AtomSep.IPM.instIpmLogicAtomSep 0
          sha2HaclSha256Update_l1.allocas ab ∗
        matchGprList 0 rets fun _ =>
          ptsTo a0 dqBlk bs ∗ ptsTo a2 .full (shaStateBytes (sha256CompressState st (bs.take 64)))))
      tailPost onExit 17
      [.int .w64 a0, .int .w64 a2, .int .w64 (ab 0 + 64#64)] := by
  let block := bs.take 64
  have hblock : block.length = 64 := by dsimp [block]; rw [List.length_take]; omega
  have hbs_split : ptsTo a0 dqBlk bs =
      (ptsTo a0 dqBlk block ∗ ptsTo (a0 + 64#64) dqBlk (bs.drop 64)) := by
    conv_lhs => rw [← List.take_append_drop 64 bs]
    rw [AtomSep.ptsTo_append (by rw [List.length_take, List.length_drop]; omega), hblock]
  conv => arg 1; rw [hbs_split, ptsTo_block64_eq_cells32 a0 dqBlk block hblock,
      ptsTo_shaStateBytes_eq_cells32 a2 .full st,
      sha256A_3 st.toList block, sha256A_2 st.toList block,
      sha256A_1 st.toList block, sha256A_0 st.toList block,
      sha256E_3 st.toList block, sha256E_2 st.toList block,
      sha256E_1 st.toList block, sha256E_0 st.toList block]
  v5_hacl_run hblock
  prog_reclaim
  rw [hbs_split, ptsTo_block64_eq_cells32 a0 dqBlk block hblock,
      ptsTo_shaStateBytes_eq_cells32 a2 .full (sha256CompressState st block),
      sha256CompressState_toList, sha256CompressBlock_eq_sha256AE st.toList block st.2]
  simp only [List.getD_cons_zero, List.getD_cons_succ, matchGprList]
  sep_perm

public section

/-- `AbiCallOk` for `libcrux_sha2::hacl::sha256_update` at its atom address. -/
theorem hacl_sha256_update_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (blkA : BitVec 64) (dqBlk : Dfrac) (bs : List (BitVec 8))
    (stA : BitVec 64) (st : ShaState)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom.id)
      ctx
      (haclSha256UpdateSpec blkA dqBlk bs stA st) := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom sha2HaclSha256Update_hints pl :=
    Entails.trans (by sep_perm)
      (atomLiveVeneersLoaded_of_relocs fun r hr hk hl =>
        (haclUpdate_no_live_relocs r hr hk hl).elim)
  refine abiCallOk_of_midFn_ext 0 0 4 0 sha2HaclSha256Update_l1 [] 160
    (fun xs => match xs with
      | [a0, a1, a2, a3] =>
        ⌜a0 = blkA ∧ a1.toNat = bs.length ∧ 64 ≤ bs.length ∧
          blkA.toNat + bs.length ≤ 2 ^ 64 ∧
          a2 = stA ∧ 8 ≤ a3.toNat ∧ stA.toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsTo blkA dqBlk bs ∗
        ptsTo stA .full (shaStateBytes st)
      | _ => ⌜False⌝)
    (fun _ _ =>
      ptsTo blkA dqBlk bs ∗
      ptsTo stA .full (shaStateBytes (sha256CompressState st (bs.take 64))))
    (fun rb => by dsimp only [haclSha256UpdateSpec, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
    (fun rb rb' => by dsimp only [haclSha256UpdateSpec, ProofLib.Arm64.V5.aapcs64GprVals]; exact Entails.rfl)
    (fun envCtx _ _ _ _ =>
      arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
        rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl ctx
        sha2HaclSha256Update_ccTable (aapcs64CallConv 4 0 0 0 false)
        sha2HaclSha256Update_hints sha2HaclSha256Update_l1 envCtx 0 (fun _ => 0)
        haclUpdate_ccTable_lookup0 haclUpdate_pres haclUpdate_l1_no_tls hcode hVen
        sha2HaclSha256Update_atom_ok (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
        (hTailTop := Or.inr (Or.inr fun _ h => nomatch h)))
    (fun xs hLen => by
      match xs, hLen with
      | [a0, a1, a2, a3], _ =>
        refine Entails.trans (AtomSep.sepConj_elim_right ctx _) ?_
        prog_inline; intro ab _
        rw [sepConj_assoc]
        refine AtomSep.pure_sepConj_elim_left ?_
        rintro ⟨rfl, hx1_len, hbs64, hbnd_blk0, rfl, hx3_ge8, hbnd_st⟩
        iterate 17 (prog_enter; prog_steps_block; prog_branch_false by
          exact bv64_cmp_ls_false (by omega) (by decide +kernel))
        prog_alloca_split (ab 0) into [8, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
        exact haclUpdate_blk17_ok hbs64 hbnd_blk0)
    (hEntryCc := haclUpdate_ccTable_lookup0)
    (hNodup := List.nodup_nil)
    (hSelfNotIn := List.not_mem_nil)

/-- `AbiCallOk` for `libcrux_sha2::hacl::sha256_update` at `pl.symAddr haclSha256UpdateSym`. -/
theorem hacl_sha256_update_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (blkA : BitVec 64) (dqBlk : Dfrac) (bs : List (BitVec 8))
    (stA : BitVec 64) (st : ShaState)
    (hsym : pl.symAddr haclSha256UpdateSym =
      pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl) :
    AbiCallOk onExit (pl.symAddr haclSha256UpdateSym) ctx
      (haclSha256UpdateSpec blkA dqBlk bs stA st) := by
  rw [hsym]; exact hacl_sha256_update_atom_ok blkA dqBlk bs stA st hcode

end

end LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdate
