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

section V5MemSteps
variable {prog : ProofLib.Core.V5.MidProg} {ext : Arm64EnvCtx} {cfg : arm64V4Arch.CallCfg}
  {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}

private abbrev haclArch (prog : ProofLib.Core.V5.MidProg) (ext : Arm64EnvCtx)
    (cfg : arm64V4Arch.CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop) :=
  ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit

private abbrev haclWp (prog : ProofLib.Core.V5.MidProg) (ext : Arm64EnvCtx) (cfg : arm64V4Arch.CallCfg)
    (ab : AllocaId → BitVec 64) (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (k : List Val → SepProp) (ops : List Op) (env : List Val) : SepProp :=
  wpOps (haclArch prog ext cfg onExit) .erased ext cfg ab onExit ops env k

private theorem v5_wpOps_load32_u32 {aIdx : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp} {a : BitVec 64} {dq : Dfrac} {v : BitVec 32}
    (hPull : P = ptsToU32 a dq v ∗ F) (hAddr : (envGet env aIdx).as64 = a)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w32 v :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.load .w32 aIdx :: rest) env :=
  ProofLib.Core.V5.wpOps_load_ptsTo_pulled_erased (A := haclArch prog ext cfg onExit) (w := .w32)
    (a := a) (dq := dq) (bs := leBytes32 v) hPull hAddr rfl (by rw [ProofLib.V4.Tactics.val_decodeLE_w32]; exact hCont)

private theorem v5_wpOps_load64_u64 {aIdx : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp} {a : BitVec 64} {dq : Dfrac} {v : BitVec 64}
    (hPull : P = ptsToU64 a dq v ∗ F) (hAddr : (envGet env aIdx).as64 = a)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w64 v :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.load .w64 aIdx :: rest) env :=
  ProofLib.Core.V5.wpOps_load_ptsTo_pulled_erased (A := haclArch prog ext cfg onExit) (w := .w64)
    (a := a) (dq := dq) (bs := leBytes64 v) hPull hAddr rfl (by rw [ProofLib.V4.Tactics.val_decodeLE_w64]; exact hCont)

private theorem v5_wpOps_store32_u32 {aIdx vIdx : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp} {a : BitVec 64} {oldV newV : BitVec 32}
    (hPull : P = ptsToU32 a .full oldV ∗ F) (hAddr : (envGet env aIdx).as64 = a) (hVal : envGet env vIdx = .int .w32 newV)
    (hCont : (ptsToU32 a .full newV ∗ F) ⊢ haclWp prog ext cfg ab onExit k rest env) :
    P ⊢ haclWp prog ext cfg ab onExit k (.store .w32 aIdx vIdx :: rest) env :=
  ProofLib.Core.V5.wpOps_store_full_pulled_erased (A := haclArch prog ext cfg onExit) (w := .w32)
    (a := a) (oldBs := leBytes32 oldV) (v := .int .w32 newV) hPull hAddr hVal rfl
    (by rw [ProofLib.V4.Tactics.val_encodeLE_w32]; exact hCont)

private theorem v5_wpOps_store32_uninit {aIdx vIdx : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp} {a : BitVec 64} {newV : BitVec 32}
    (hPull : P = ptsToUninit a 4 ∗ F) (hAddr : (envGet env aIdx).as64 = a) (hVal : envGet env vIdx = .int .w32 newV)
    (hCont : (ptsToU32 a .full newV ∗ F) ⊢ haclWp prog ext cfg ab onExit k rest env) :
    P ⊢ haclWp prog ext cfg ab onExit k (.store .w32 aIdx vIdx :: rest) env :=
  ProofLib.Core.V5.wpOps_store_uninit_exact_pulled_erased (A := haclArch prog ext cfg onExit) (w := .w32)
    (a := a) (v := .int .w32 newV) hPull hAddr hVal (by rw [ProofLib.V4.Tactics.val_encodeLE_w32]; exact hCont)

private theorem v5_wpOps_store64_uninit {aIdx vIdx : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp} {a : BitVec 64} {newV : BitVec 64}
    (hPull : P = ptsToUninit a 8 ∗ F) (hAddr : (envGet env aIdx).as64 = a) (hVal : envGet env vIdx = .int .w64 newV)
    (hCont : (ptsToU64 a .full newV ∗ F) ⊢ haclWp prog ext cfg ab onExit k rest env) :
    P ⊢ haclWp prog ext cfg ab onExit k (.store .w64 aIdx vIdx :: rest) env :=
  ProofLib.Core.V5.wpOps_store_uninit_exact_pulled_erased (A := haclArch prog ext cfg onExit) (w := .w64)
    (a := a) (v := .int .w64 newV) hPull hAddr hVal (by rw [ProofLib.V4.Tactics.val_encodeLE_w64]; exact hCont)

end V5MemSteps

private theorem nat_rfl (n : Nat) : n = n := rfl
private theorem envGet_as64 {env : List Val} {aIdx : VarId} {target : BitVec 64}
    (h : envGet env aIdx = .int .w64 target) : (envGet env aIdx).as64 = target := by rw [h]
private theorem envGet_at0 (v0 : Val) (env : List Val) : envGet (v0 :: env) 0 = v0 := rfl
private theorem envGet_at1 (v0 v1 : Val) (env : List Val) : envGet (v0 :: v1 :: env) 1 = v1 := rfl
private theorem envGet_skip1 (v0 : Val) (env : List Val) {n : Nat} {res : Val}
    (h : envGet env n = res) : envGet (v0 :: env) (n + 1) = res := h
private theorem envGet_skip2 (v0 v1 : Val) (env : List Val) {n : Nat} {res : Val}
    (h : envGet env n = res) : envGet (v0 :: v1 :: env) (n + 2) = res := h
private theorem envGet_skip4 (v0 v1 v2 v3 : Val) (env : List Val) {n : Nat} {res : Val}
    (h : envGet env n = res) : envGet (v0 :: v1 :: v2 :: v3 :: env) (n + 4) = res := h
private theorem envGet_skip8 (v0 v1 v2 v3 v4 v5 v6 v7 : Val) (env : List Val) {n : Nat} {res : Val}
    (h : envGet env n = res) : envGet (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: env) (n + 8) = res := h
private theorem envGet_skip16 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : Val) (env : List Val) {n : Nat} {res : Val} (h : envGet env n = res) :
    envGet (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: v12 :: v13 :: v14 :: v15 :: env) (n + 16) = res := h
private theorem envGet_skip32 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : Val) (env : List Val) {n : Nat} {res : Val} (h : envGet env n = res) :
    envGet (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: v12 :: v13 :: v14 :: v15 :: v16 :: v17 :: v18 :: v19 :: v20 :: v21 :: v22 :: v23 :: v24 :: v25 :: v26 :: v27 :: v28 :: v29 :: v30 :: v31 :: env) (n + 32) = res := h
private theorem envGet_skip64 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52 v53 v54 v55 v56 v57 v58 v59 v60 v61 v62 v63 : Val) (env : List Val) {n : Nat} {res : Val} (h : envGet env n = res) :
    envGet (v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: v12 :: v13 :: v14 :: v15 :: v16 :: v17 :: v18 :: v19 :: v20 :: v21 :: v22 :: v23 :: v24 :: v25 :: v26 :: v27 :: v28 :: v29 :: v30 :: v31 :: v32 :: v33 :: v34 :: v35 :: v36 :: v37 :: v38 :: v39 :: v40 :: v41 :: v42 :: v43 :: v44 :: v45 :: v46 :: v47 :: v48 :: v49 :: v50 :: v51 :: v52 :: v53 :: v54 :: v55 :: v56 :: v57 :: v58 :: v59 :: v60 :: v61 :: v62 :: v63 :: env) (n + 64) = res := h

section V5PureSteps
variable {prog : ProofLib.Core.V5.MidProg} {ext : Arm64EnvCtx} {cfg : arm64V4Arch.CallCfg}
  {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
  {k : List Val → SepProp}

private theorem v5_wpOps_const32 {c : BitVec 32} {rest : List Op} {env : List Val} {P : SepProp}
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w32 c :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure (.const .w32 c) [] :: rest) env :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := haclArch prog ext cfg onExit)
    (ProofLib.Core.V5.evalCorePureOp_const _ ab _ .w32 c) hCont

private theorem v5_wpOps_trunc32_zext64 {i0 : VarId} {rest : List Op} {env : List Val} {y : BitVec 32} {P : SepProp}
    (h0 : envGet env i0 = .int .w64 (BitVec.zeroExtend 64 y))
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w32 y :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure (.trunc .w64 .w32) [i0] :: rest) env :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := haclArch prog ext cfg onExit)
    (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h0, ProofLib.Core.V5.evalCorePureOp_trunc, trunc32_zext64]) hCont

private theorem v5_wpOps_trunc2_zext64 {i0 i1 : VarId} {rest : List Op} {env : List Val} {y0 y1 : BitVec 32} {P : SepProp}
    (h0 : envGet env i0 = .int .w64 (BitVec.zeroExtend 64 y0))
    (h1 : envGet env i1 = .int .w64 (BitVec.zeroExtend 64 y1))
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w32 y1 :: .int .w32 y0 :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure (.trunc .w64 .w32) [i0] :: .pure (.trunc .w64 .w32) [i1 + 1] :: rest) env :=
  v5_wpOps_trunc32_zext64 h0 (v5_wpOps_trunc32_zext64 h1 hCont)

private theorem v5_wpOps_zext32_64 {i0 : VarId} {rest : List Op} {env : List Val} {x : BitVec 32} {P : SepProp}
    (h0 : envGet env i0 = .int .w32 x)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w64 (BitVec.zeroExtend 64 x) :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure (.zext .w32 .w64) [i0] :: rest) env :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := haclArch prog ext cfg onExit)
    (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h0, ProofLib.Core.V5.evalCorePureOp_zext]) hCont

private theorem v5_wpOps_add32 {i0 i1 : VarId} {rest : List Op} {env : List Val} {a b : BitVec 32} {P : SepProp}
    (h0 : envGet env i0 = .int .w32 a) (h1 : envGet env i1 = .int .w32 b)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w32 (a + b) :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure (.bin .add .w32) [i0, i1] :: rest) env :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := haclArch prog ext cfg onExit)
    (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h0, h1, ProofLib.Core.V5.evalCorePureOp_bin_add]) hCont

private theorem v5_wpOps_add32_fold {i0 i1 : VarId} {rest : List Op} {env : List Val} {a b r : BitVec 32} {P : SepProp}
    (h0 : envGet env i0 = .int .w32 a) (h1 : envGet env i1 = .int .w32 b) (hEq : a + b = r)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w32 r :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure (.bin .add .w32) [i0, i1] :: rest) env :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := haclArch prog ext cfg onExit)
    (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h0, h1, ProofLib.Core.V5.evalCorePureOp_bin_add, hEq]) hCont

private theorem v5_wpOps_xor32 {i0 i1 : VarId} {rest : List Op} {env : List Val} {a b : BitVec 32} {P : SepProp}
    (h0 : envGet env i0 = .int .w32 a) (h1 : envGet env i1 = .int .w32 b)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w32 (a ^^^ b) :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure (.bin .xor .w32) [i0, i1] :: rest) env :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := haclArch prog ext cfg onExit)
    (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h0, h1, ProofLib.Core.V5.evalCorePureOp_bin_xor]) hCont

private theorem v5_wpOps_and32 {i0 i1 : VarId} {rest : List Op} {env : List Val} {a b : BitVec 32} {P : SepProp}
    (h0 : envGet env i0 = .int .w32 a) (h1 : envGet env i1 = .int .w32 b)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w32 (a &&& b) :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure (.bin .and .w32) [i0, i1] :: rest) env :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := haclArch prog ext cfg onExit)
    (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h0, h1, ProofLib.Core.V5.evalCorePureOp_bin_and]) hCont

private theorem v5_wpOps_or32 {i0 i1 : VarId} {rest : List Op} {env : List Val} {a b : BitVec 32} {P : SepProp}
    (h0 : envGet env i0 = .int .w32 a) (h1 : envGet env i1 = .int .w32 b)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w32 (a ||| b) :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure (.bin .or .w32) [i0, i1] :: rest) env :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := haclArch prog ext cfg onExit)
    (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h0, h1, ProofLib.Core.V5.evalCorePureOp_bin_or]) hCont

private theorem v5_wpOps_ror32 {i0 i1 : VarId} {rest : List Op} {env : List Val} {a b : BitVec 32} {s : Nat} {P : SepProp}
    (h0 : envGet env i0 = .int .w32 a) (h1 : envGet env i1 = .int .w32 b) (hs : b.toNat % 32 = s)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w32 (BitVec.rotateRight a s) :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure (.bin .ror .w32) [i0, i1] :: rest) env :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := haclArch prog ext cfg onExit)
    (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h0, h1, ProofLib.Core.V5.evalCorePureOp_bin_ror, ProofLib.V4.W.bits, hs]) hCont

private theorem v5_wpOps_lshr32 {i0 i1 : VarId} {rest : List Op} {env : List Val} {a b : BitVec 32} {s : Nat} {P : SepProp}
    (h0 : envGet env i0 = .int .w32 a) (h1 : envGet env i1 = .int .w32 b) (hs : b.toNat % 32 = s)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w32 (a >>> s) :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure (.bin .lshr .w32) [i0, i1] :: rest) env :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := haclArch prog ext cfg onExit)
    (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h0, h1, ProofLib.Core.V5.evalCorePureOp_bin_lshr, ProofLib.V4.W.bits, hs]) hCont

private theorem v5_wpOps_not32 {i0 : VarId} {rest : List Op} {env : List Val} {a : BitVec 32} {P : SepProp}
    (h0 : envGet env i0 = .int .w32 a)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w32 (~~~a) :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure (.un .not .w32) [i0] :: rest) env :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := haclArch prog ext cfg onExit)
    (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h0, ProofLib.Core.V5.evalCorePureOp_un_not]) hCont

private theorem v5_wpOps_pure0_eq {pop : ProofLib.V4.CorePureOp} {rest : List Op} {env : List Val} {val : Val} {P : SepProp}
    (hEval : ProofLib.V4.evalCorePureOp ((haclArch prog ext cfg onExit).symAddr ext) ab ((haclArch prog ext cfg onExit).tlsBase cfg) pop [] = val)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (val :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure pop [] :: rest) env :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := haclArch prog ext cfg onExit) hEval hCont

private theorem v5_wpOps_pure1_eq {pop : ProofLib.V4.CorePureOp} {i0 : VarId} {rest : List Op} {env : List Val} {v0 val : Val} {P : SepProp}
    (h0 : envGet env i0 = v0)
    (hEval : ProofLib.V4.evalCorePureOp ((haclArch prog ext cfg onExit).symAddr ext) ab ((haclArch prog ext cfg onExit).tlsBase cfg) pop [v0] = val)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (val :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure pop [i0] :: rest) env :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := haclArch prog ext cfg onExit)
    (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h0]; exact hEval) hCont

private theorem v5_wpOps_pure2_eq {pop : ProofLib.V4.CorePureOp} {i0 i1 : VarId} {rest : List Op} {env : List Val} {v0 v1 val : Val} {P : SepProp}
    (h0 : envGet env i0 = v0) (h1 : envGet env i1 = v1)
    (hEval : ProofLib.V4.evalCorePureOp ((haclArch prog ext cfg onExit).symAddr ext) ab ((haclArch prog ext cfg onExit).tlsBase cfg) pop [v0, v1] = val)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (val :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure pop [i0, i1] :: rest) env :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := haclArch prog ext cfg onExit)
    (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h0, h1]; exact hEval) hCont

private theorem v5_wpOps_pure1_fold32 {pop : ProofLib.V4.CorePureOp} {i0 : VarId} {rest : List Op} {env : List Val} {v0 : Val} {x0 x1 : BitVec 32} {P : SepProp}
    (h0 : envGet env i0 = v0)
    (hRaw : ProofLib.V4.evalCorePureOp ((haclArch prog ext cfg onExit).symAddr ext) ab ((haclArch prog ext cfg onExit).tlsBase cfg) pop [v0] = .int .w32 x0)
    (hEq : x0 = x1) (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w32 x1 :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure pop [i0] :: rest) env :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := haclArch prog ext cfg onExit)
    (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h0]; exact hRaw.trans (congrArg (Val.int .w32) hEq)) hCont

private theorem v5_wpOps_pure2_fold32 {pop : ProofLib.V4.CorePureOp} {i0 i1 : VarId} {rest : List Op} {env : List Val} {v0 v1 : Val} {x0 x1 : BitVec 32} {P : SepProp}
    (h0 : envGet env i0 = v0) (h1 : envGet env i1 = v1)
    (hRaw : ProofLib.V4.evalCorePureOp ((haclArch prog ext cfg onExit).symAddr ext) ab ((haclArch prog ext cfg onExit).tlsBase cfg) pop [v0, v1] = .int .w32 x0)
    (hEq : x0 = x1) (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w32 x1 :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure pop [i0, i1] :: rest) env :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := haclArch prog ext cfg onExit)
    (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h0, h1]; exact hRaw.trans (congrArg (Val.int .w32) hEq)) hCont

private theorem v5_wpOps_pure2_fold64 {pop : ProofLib.V4.CorePureOp} {i0 i1 : VarId} {rest : List Op} {env : List Val} {v0 v1 : Val} {x0 x1 : BitVec 64} {P : SepProp}
    (h0 : envGet env i0 = v0) (h1 : envGet env i1 = v1)
    (hRaw : ProofLib.V4.evalCorePureOp ((haclArch prog ext cfg onExit).symAddr ext) ab ((haclArch prog ext cfg onExit).tlsBase cfg) pop [v0, v1] = .int .w64 x0)
    (hEq : x0 = x1) (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w64 x1 :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure pop [i0, i1] :: rest) env :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := haclArch prog ext cfg onExit)
    (by simp only [ProofLib.V4.envGetList, List.map_cons, List.map_nil, h0, h1]; exact hRaw.trans (congrArg (Val.int .w64) hEq)) hCont

private theorem v5_wpOps_add32_zext {i0 i1 : VarId} {rest : List Op} {env : List Val} {a b : BitVec 32} {P : SepProp}
    (h0 : envGet env i0 = .int .w32 a) (h1 : envGet env i1 = .int .w32 b)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w64 (BitVec.zeroExtend 64 (a + b)) :: .int .w32 (a + b) :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure (.bin .add .w32) [i0, i1] :: .pure (.zext .w32 .w64) [0] :: rest) env :=
  v5_wpOps_add32 h0 h1 (v5_wpOps_zext32_64 rfl hCont)
private theorem v5_wpOps_add32_fold_zext {i0 i1 : VarId} {rest : List Op} {env : List Val} {a b r : BitVec 32} {P : SepProp}
    (h0 : envGet env i0 = .int .w32 a) (h1 : envGet env i1 = .int .w32 b) (hEq : a + b = r)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w64 (BitVec.zeroExtend 64 r) :: .int .w32 r :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure (.bin .add .w32) [i0, i1] :: .pure (.zext .w32 .w64) [0] :: rest) env :=
  v5_wpOps_add32_fold h0 h1 hEq (v5_wpOps_zext32_64 rfl hCont)
private theorem v5_wpOps_xor32_zext {i0 i1 : VarId} {rest : List Op} {env : List Val} {a b : BitVec 32} {P : SepProp}
    (h0 : envGet env i0 = .int .w32 a) (h1 : envGet env i1 = .int .w32 b)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w64 (BitVec.zeroExtend 64 (a ^^^ b)) :: .int .w32 (a ^^^ b) :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure (.bin .xor .w32) [i0, i1] :: .pure (.zext .w32 .w64) [0] :: rest) env :=
  v5_wpOps_xor32 h0 h1 (v5_wpOps_zext32_64 rfl hCont)
private theorem v5_wpOps_and32_zext {i0 i1 : VarId} {rest : List Op} {env : List Val} {a b : BitVec 32} {P : SepProp}
    (h0 : envGet env i0 = .int .w32 a) (h1 : envGet env i1 = .int .w32 b)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w64 (BitVec.zeroExtend 64 (a &&& b)) :: .int .w32 (a &&& b) :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure (.bin .and .w32) [i0, i1] :: .pure (.zext .w32 .w64) [0] :: rest) env :=
  v5_wpOps_and32 h0 h1 (v5_wpOps_zext32_64 rfl hCont)
private theorem v5_wpOps_or32_zext {i0 i1 : VarId} {rest : List Op} {env : List Val} {a b : BitVec 32} {P : SepProp}
    (h0 : envGet env i0 = .int .w32 a) (h1 : envGet env i1 = .int .w32 b)
    (hCont : P ⊢ haclWp prog ext cfg ab onExit k rest (.int .w64 (BitVec.zeroExtend 64 (a ||| b)) :: .int .w32 (a ||| b) :: env)) :
    P ⊢ haclWp prog ext cfg ab onExit k (.pure (.bin .or .w32) [i0, i1] :: .pure (.zext .w32 .w64) [0] :: rest) env :=
  v5_wpOps_or32 h0 h1 (v5_wpOps_zext32_64 rfl hCont)

end V5PureSteps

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

private meta def postFoldVal (valE hblock : Expr) : MetaM (Option (Expr × Expr × Bool)) := do
  let vc := valE.cleanupAnnotations
  if !vc.isAppOfArity ``ProofLib.V4.Val.int 2 then return none
  let wE := (vc.getArg! 0).cleanupAnnotations
  let x := (vc.getArg! 1).cleanupAnnotations
  if wE.isConstOf ``ProofLib.V4.W.w32 then
    -- 1. `trunc .w64 .w32 (zext .w32 .w64 y)` -> `y`
    if x.isAppOfArity ``BitVec.truncate 3 then
      let inner := (x.getArg! 2).cleanupAnnotations
      if inner.isAppOfArity ``BitVec.zeroExtend 3 && getNat? (inner.getArg! 0) == some 32 then
        let y := inner.getArg! 2; return some (y, mkApp (mkConst ``trunc32_zext64) y, true)
    -- 2. `0#32 ||| y` -> `y`, `c1 ||| c2` -> const
    if x.isAppOfArity ``HOr.hOr 6 then
      let a := x.getArg! 4; let b := x.getArg! 5
      match getBvLit? 32 a, getBvLit? 32 b with
      | some 0, _ => return some (b, ← mkAppOptM ``BitVec.zero_or #[mkNatLit 32, b], true)
      | _, some 0 => return some (a, ← mkAppOptM ``BitVec.or_zero #[mkNatLit 32, a], true)
      | some na, some nb => let r := mkBv 32 (na ||| nb); return some (r, mkApp4 (mkConst ``bv32_or_eq) a b r mkTrueRefl, true)
      | _, _ => pure ()
    -- 3. `c1 &&& c2` -> const
    if x.isAppOfArity ``HAnd.hAnd 6 then
      let a := x.getArg! 4; let b := x.getArg! 5
      if let (some na, some nb) := (getBvLit? 32 a, getBvLit? 32 b) then
        let r := mkBv 32 (na &&& nb); return some (r, mkApp4 (mkConst ``bv32_and_eq) a b r mkTrueRefl, true)
    -- 4. `ror` for extr amounts `{11, 13, 18, 19}` -> `setWidth 32 ((a ++ a) >>> r)`
    if x.isAppOfArity ``BitVec.rotateRight 3 then
      if let some n := getNat? (x.getArg! 2) then
        if n == 11 || n == 13 || n == 18 || n == 19 then
          let a := x.getArg! 1; let nE := mkNatLit n
          let res := mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit 64) (mkNatLit 32)
            (← mkAppM ``HShiftRight.hShiftRight #[← mkAppM ``HAppend.hAppend #[a, a], nE])
          let hLt ← mkDecideProof (← mkAppM ``LT.lt #[nE, mkNatLit 32])
          return some (res, mkApp3 (mkConst ``rotateRight_eq_extr32) a nE hLt, true)
    -- 5. `bswap .w32 (word32OfBytesLE blk off)` -> `sha256W blk (off / 4)`
    if x.isAppOfArity ``ProofLib.V4.bvBswap 2 then
      let inner := (x.getArg! 1).cleanupAnnotations
      if inner.isAppOfArity ``AsmCore.word32OfBytesLE 2 then
        let blk := inner.getArg! 0; let off := (getNat? (inner.getArg! 1)).getD 0; let idx := off / 4
        let hLt ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit idx, mkNatLit 16])
        let hEq := mkApp6 (mkConst ``bvBswap_w32_sha256W_init_off) blk (mkNatLit off) (mkNatLit idx)
          hblock hLt (mkRefl (mkConst ``Nat) (mkNatLit off))
        return some (mkApp2 (mkConst ``sha256W) blk (mkNatLit idx), hEq, true)
    -- 6. `add .w32` -> fold `sha256W`, `sha256T1`, `sha256T2`, `sha256A`, `sha256E`, `haclFinal*`
    if x.isAppOfArity ``HAdd.hAdd 6 then
      if let some (rhs, hEq) ← tryFoldAdd32 (x.getArg! 4) (x.getArg! 5) x then return some (rhs, hEq, true)
  else if wE.isConstOf ``ProofLib.V4.W.w64 then
    if x.isAppOfArity ``HAdd.hAdd 6 then
      if let some kb := getBvLit? 64 (x.getArg! 5) then
        let (base, ka) := splitAddr (x.getArg! 4); let kc := (ka + kb) % (2 ^ 64)
        if ka == 0 && kb == 0 then return some (base, ← mkAppOptM ``BitVec.add_zero #[mkNatLit 64, base], false)
        else if ka != 0 then
          if kc == 0 then return some (base, mkApp4 (mkConst ``bv64_add_const_zero) base (mkBv 64 ka) (x.getArg! 5) mkTrueRefl, false)
          else return some (← mkAddC64 base kc, mkApp5 (mkConst ``bv64_add_const_fold) base (mkBv 64 ka) (x.getArg! 5) (mkBv 64 kc) mkTrueRefl, false)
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

private meta structure EnvGetCache where
  lens : Std.HashMap Expr Nat := {}
  skipHeads : Std.HashMap (Nat × Expr) (Expr × Expr) := {}
  proofs : Std.HashMap (Expr × Nat) (Expr × Expr) := {}

private meta partial def getEnvLenCached (e : Expr) : StateT EnvGetCache MetaM Nat := do
  if let some n := (← get).lens.get? e then return n
  let c := e.cleanupAnnotations
  let n ← if c.isAppOfArity ``List.cons 3 then return (← getEnvLenCached (c.getArg! 2)) + 1 else pure 0
  modify fun s => { s with lens := s.lens.insert e n }
  return n

private meta def peelEnvCons (e : Expr) (k : Nat) : Option (Array Expr × Expr) := Id.run do
  let mut cur := e
  let mut vs : Array Expr := Array.mkEmpty k
  for _ in [0:k] do
    let c := cur.cleanupAnnotations
    if c.isAppOfArity ``List.cons 3 then
      vs := vs.push (c.getArg! 1); cur := c.getArg! 2
    else return none
  return some (vs, cur)

private meta partial def proveEnvGetCached (envExpr : Expr) (idx : Nat) :
    StateT EnvGetCache MetaM (Expr × Expr) := do
  if let some hit := (← get).proofs.get? (envExpr, idx) then return hit
  let resPair : Expr × Expr ← do
    if idx == 0 then
      let c := envExpr.cleanupAnnotations
      if c.isAppOfArity ``List.cons 3 then
        let v0 := c.getArg! 1; let tl := c.getArg! 2
        pure (v0, mkApp2 (mkConst ``envGet_at0) v0 tl)
      else
        ProofLib.Core.V5.evalEnvGetPf envExpr (mkNatLit 0) 1024
    else if idx == 1 then
      if let some (vs, tl) := peelEnvCons envExpr 2 then
        pure (vs[1]!, mkApp3 (mkConst ``envGet_at1) vs[0]! vs[1]! tl)
      else
        ProofLib.Core.V5.evalEnvGetPf envExpr (mkNatLit 1) 1024
    else
      -- Fenwick-aligned power-of-2 stride so every lookup funnels into shared power-of-2 checkpoints.
      let len ← getEnvLenCached envExpr
      let (stride, lemName) :=
        if len % 64 == 0 && idx >= 64 then (64, ``envGet_skip64)
        else if len % 32 == 0 && idx >= 32 then (32, ``envGet_skip32)
        else if len % 16 == 0 && idx >= 16 then (16, ``envGet_skip16)
        else if len % 8 == 0 && idx >= 8 then (8, ``envGet_skip8)
        else if len % 4 == 0 && idx >= 4 then (4, ``envGet_skip4)
        else if len % 2 == 0 && idx >= 2 then (2, ``envGet_skip2)
        else (1, ``envGet_skip1)
      let headTail? ← do
        if let some ht := (← get).skipHeads.get? (stride, envExpr) then pure (some ht)
        else if let some (vs, tail) := peelEnvCons envExpr stride then
          let head := mkAppN (mkConst lemName) (vs.push tail)
          modify fun s => { s with skipHeads := s.skipHeads.insert (stride, envExpr) (head, tail) }
          pure (some (head, tail))
        else pure none
      match headTail? with
      | some (head, tail) =>
        let i' := idx - stride
        let (val, subPf) ← proveEnvGetCached tail i'
        pure (val, mkApp3 head (mkNatLit i') val subPf)
      | none =>
        ProofLib.Core.V5.evalEnvGetPf envExpr (mkNatLit idx) 1024
  modify fun s => { s with proofs := s.proofs.insert (envExpr, idx) resPair }
  return resPair

private meta partial def proveEnvGetListCached (envExpr argVarsExpr : Expr) :
    StateT EnvGetCache MetaM (Expr × Expr) := do
  let mut vs := argVarsExpr.cleanupAnnotations
  while vs.isLet do vs := (vs.letBody!.instantiate1 vs.letValue!).cleanupAnnotations
  if vs.isAppOfArity ``List.nil 1 then
    return (mkApp (mkConst ``List.nil [0]) valTy, mkApp (mkConst ``ProofLib.Core.V5.envGetList_nil) envExpr)
  if vs.isAppOfArity ``List.cons 3 then
    let v := vs.getArg! 1; let tl := vs.getArg! 2
    let some idx := getNat? v | return ← ProofLib.Core.V5.evalEnvGetListPf envExpr argVarsExpr 1024
    let (vVal, vPf) ← proveEnvGetCached envExpr idx
    let (restVals, restPf) ← proveEnvGetListCached envExpr tl
    let consVal := mkApp3 (mkConst ``List.cons [0]) valTy vVal restVals
    let pf := mkApp7 (mkConst ``ProofLib.Core.V5.envGetList_cons_eq) envExpr v tl vVal restVals vPf restPf
    return (consVal, pf)
  ProofLib.Core.V5.evalEnvGetListPf envExpr argVarsExpr 1024

private meta def stepV5Mem (prog arch envCtx cfg ab onExit op rest env P k : Expr)
    (g : MVarId) (cache : IO.Ref EnvGetCache) : TacticM Unit := do
  let op := op.cleanupAnnotations
  let atoms := collectAtoms P
  let getCached (idx : Nat) : MetaM (Expr × Expr) := do
    let st ← cache.get
    let (res, st') ← (proveEnvGetCached env idx).run st
    cache.set st'
    return res
  let commit (newEnv newP : Expr) (mkPrf : Expr → MetaM Expr) : TacticM Unit := do
    let rhs' := mkApp10 (mkConst ``ProofLib.V4.wpOps) (mkConst ``AtomSep.SepProp) arch
      (mkConst ``ProofLib.V4.LeakModel.erased) envCtx cfg ab onExit rest newEnv k
    let next ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``AtomSep.Entails) newP rhs')
    g.assign (← mkPrf next); setGoals [next.mvarId!]
  let mkU32 (addr v : Expr) := mkApp3 (mkConst ``AtomSep.ptsToU32) addr (mkConst ``AtomSep.Dfrac.full) v
  let mkU64 (addr v : Expr) := mkApp3 (mkConst ``AtomSep.ptsToU64) addr (mkConst ``AtomSep.Dfrac.full) v
  if op.isAppOfArity ``ProofLib.V4.Op.load 2 then
    let w := (op.getArg! 0).cleanupAnnotations; let aIdxE := op.getArg! 1
    let some aIdx := getNat? aIdxE | throwError "v5_hacl: non-nat load idx {aIdxE}"
    let (addrVal, hGetA) ← getCached aIdx
    let target := (addrVal.cleanupAnnotations).getArg! 1
    let hAddr := mkApp4 (mkConst ``envGet_as64) env aIdxE target hGetA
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
    let some aIdx := getNat? aIdxE | throwError "v5_hacl: non-nat store addr idx {aIdxE}"
    let some vIdx := getNat? vIdxE | throwError "v5_hacl: non-nat store val idx {vIdxE}"
    let (addrVal, hGetA) ← getCached aIdx
    let (valE, hVal) ← getCached vIdx
    let target := (addrVal.cleanupAnnotations).getArg! 1
    let hAddr := mkApp4 (mkConst ``envGet_as64) env aIdxE target hGetA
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

private meta partial def unpackArgVarExprs (argVarsExpr : Expr) : Option (List Expr) :=
  let rec go (vs : Expr) : Option (List Expr) :=
    let vs := vs.cleanupAnnotations
    if vs.isLet then go (vs.letBody!.instantiate1 vs.letValue!)
    else if vs.isAppOfArity ``List.nil 1 then some []
    else if vs.isAppOfArity ``List.cons 3 then
      (go (vs.getArg! 2)).map (vs.getArg! 1 :: ·)
    else none
  go argVarsExpr

private meta structure HaclStepHeads where
  mk ::
  (k prog symAddr tlsBase wpOps const32 trunc32Zext64 trunc2Zext64 zext32_64
   add32 add32Zext add32Fold add32FoldZext xor32 xor32Zext and32 and32Zext or32 or32Zext
   ror32 lshr32 not32 pure0Eq pure1Eq pure2Eq pure1Fold32 pure2Fold32 pure2Fold64 : Expr)

private meta def v5HaclRunCore (hb : Ident) : TacticM Unit := withMainContext do
  let hblock ← getFVarFromUserName hb.getId
  let origGoal ← getMainGoal
  let origTy ← instantiateMVars (← origGoal.getType)
  let mut chunkOuter : MVarId := origGoal
  let mut chunkInner ← mkFreshExprSyntheticOpaqueMVar origTy
  let mut opsInChunk : Nat := 0
  let w32C := mkConst ``ProofLib.V4.W.w32
  let w64C := mkConst ``ProofLib.V4.W.w64
  let valIntC := mkConst ``ProofLib.V4.Val.int
  let entC := mkConst ``AtomSep.Entails
  let wpOpsC := mkConst ``ProofLib.V4.wpOps
  let sepPropC := mkConst ``AtomSep.SepProp
  let erasedC := mkConst ``ProofLib.V4.LeakModel.erased
  let natRflC := mkConst ``nat_rfl
  let envCache ← IO.mkRef ({} : EnvGetCache)
  let getEnvPf (env : Expr) (iExpr : Expr) : MetaM (Expr × Expr) := do
    let some idx := getNat? iExpr | throwError "v5_hacl: non-nat var idx {iExpr}"
    let st ← envCache.get
    let (res, st') ← (proveEnvGetCached env idx).run st
    envCache.set st'
    return res
  let stripLets (e : Expr) : Expr := Id.run do
    let mut cur := e.cleanupAnnotations
    while cur.isLet do
      cur := (cur.letBody!.instantiate1 cur.letValue!).cleanupAnnotations
    return cur
  let mkHeads (arch envCtx cfg ab onExit k : Expr) : MetaM HaclStepHeads := do
    let p := (← whnfR arch).getArg! 3
    let mk (n : Name) := mkAppN (mkConst n) #[p, envCtx, cfg, ab, onExit, k]
    return {
      k, prog := p,
      symAddr := mkApp3 (mkConst ``ProofLib.V4.V4Arch.symAddr) sepPropC arch envCtx,
      tlsBase := mkApp3 (mkConst ``ProofLib.V4.V4Arch.tlsBase) sepPropC arch cfg,
      wpOps := mkAppN wpOpsC #[sepPropC, arch, erasedC, envCtx, cfg, ab, onExit],
      const32 := mk ``v5_wpOps_const32, trunc32Zext64 := mk ``v5_wpOps_trunc32_zext64,
      trunc2Zext64 := mk ``v5_wpOps_trunc2_zext64, zext32_64 := mk ``v5_wpOps_zext32_64,
      add32 := mk ``v5_wpOps_add32, add32Zext := mk ``v5_wpOps_add32_zext,
      add32Fold := mk ``v5_wpOps_add32_fold, add32FoldZext := mk ``v5_wpOps_add32_fold_zext,
      xor32 := mk ``v5_wpOps_xor32, xor32Zext := mk ``v5_wpOps_xor32_zext,
      and32 := mk ``v5_wpOps_and32, and32Zext := mk ``v5_wpOps_and32_zext,
      or32 := mk ``v5_wpOps_or32, or32Zext := mk ``v5_wpOps_or32_zext,
      ror32 := mk ``v5_wpOps_ror32, lshr32 := mk ``v5_wpOps_lshr32, not32 := mk ``v5_wpOps_not32,
      pure0Eq := mk ``v5_wpOps_pure0_eq, pure1Eq := mk ``v5_wpOps_pure1_eq, pure2Eq := mk ``v5_wpOps_pure2_eq,
      pure1Fold32 := mk ``v5_wpOps_pure1_fold32, pure2Fold32 := mk ``v5_wpOps_pure2_fold32, pure2Fold64 := mk ``v5_wpOps_pure2_fold64 }
  let mut cached? : Option HaclStepHeads := none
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
      cached? := none
      opsInChunk := opsInChunk + 1
    else if rhs.isAppOfArity ``ProofLib.V4.wpTerm 10 then
      let termE := (rhs.getArg! 8).cleanupAnnotations
      if termE.isAppOfArity ``ProofLib.V4.Term.br 2 then
        let arch := rhs.getArg! 1; let envCtx := rhs.getArg! 3; let blkId := rhs.getArg! 4
        let jump := rhs.getArg! 5; let post := rhs.getArg! 6; let tailPost := rhs.getArg! 7
        let env := rhs.getArg! 9
        let target := termE.getArg! 0; let args := termE.getArg! 1
        let st ← envCache.get
        let ((vs, hArgs), st') ← (proveEnvGetListCached env args).run st
        envCache.set st'
        let next ← mkFreshExprSyntheticOpaqueMVar (mkApp2 entC P (mkApp2 jump target vs))
        let pf := mkAppN (mkConst ``ProofLib.V4.Tactics.wpTerm_br_erased_eq)
          #[sepPropC, arch, envCtx, blkId, target, jump, post, tailPost,
            args, env, vs, P, hArgs, next]
        g.assign pf
        setGoals [next.mvarId!]
        cached? := none
        opsInChunk := opsInChunk + 1
      else break
    else if rhs.isAppOfArity ``ProofLib.V4.wpOps 10 then
      let arch := rhs.getArg! 1; let envCtx := rhs.getArg! 3; let cfg := rhs.getArg! 4
      let ab := rhs.getArg! 5; let onExit := rhs.getArg! 6
      let ops0 := stripLets (rhs.getArg! 7)
      let env0 := rhs.getArg! 8; let k := rhs.getArg! 9
      if ops0.isAppOfArity ``List.nil 1 then
        if !(← ProofLib.Core.V5.runProgFastStep true) then break
        cached? := none
        opsInChunk := opsInChunk + 1
      else if ops0.isAppOfArity ``List.cons 3 then
        let H ← match cached? with
          | some h => if h.k == k then pure h else do let h' ← mkHeads arch envCtx cfg ab onExit k; cached? := some h'; pure h'
          | none => do let h' ← mkHeads arch envCtx cfg ab onExit k; cached? := some h'; pure h'
        let op := (ops0.getArg! 1).cleanupAnnotations; let rest := ops0.getArg! 2
        if op.isAppOfArity ``ProofLib.V4.Op.pure 2 then
          let pop := (op.getArg! 0).cleanupAnnotations; let argVars := op.getArg! 1
          let some varExprs := unpackArgVarExprs argVars | throwError "v5_hacl: unpack argVars failed"
          let argPairs ← varExprs.mapM fun ie => getEnvPf env0 ie
          let argElems := argPairs.map Prod.fst
          let argPfs := argPairs.map Prod.snd
          let emit (valFinal : Expr) (mkPf : Expr → Expr) : TacticM Unit := do
            let rhs' := mkApp3 H.wpOps rest (mkValCons valFinal env0) k
            let next ← mkFreshExprSyntheticOpaqueMVar (mkApp2 entC P rhs')
            g.assign (mkPf next)
            setGoals [next.mvarId!]
          let emit2 (rest2 : Expr) (vFirst vSecond : Expr) (mkPf : Expr → Expr) : TacticM Unit := do
            let rhs' := mkApp3 H.wpOps rest2 (mkValCons vSecond (mkValCons vFirst env0)) k
            let next ← mkFreshExprSyntheticOpaqueMVar (mkApp2 entC P rhs')
            g.assign (mkPf next)
            setGoals [next.mvarId!]
          let nextZext0? : Option Expr := Id.run do
            let r := stripLets rest
            if !r.isAppOfArity ``List.cons 3 then return none
            let op2 := (r.getArg! 1).cleanupAnnotations
            if !op2.isAppOfArity ``ProofLib.V4.Op.pure 2 then return none
            let p2 := (op2.getArg! 0).cleanupAnnotations
            let av2 := (op2.getArg! 1).cleanupAnnotations
            if p2.isAppOfArity ``ProofLib.V4.CorePureOp.zext 2 &&
               (p2.getArg! 0).cleanupAnnotations.isConstOf ``ProofLib.V4.W.w32 &&
               (p2.getArg! 1).cleanupAnnotations.isConstOf ``ProofLib.V4.W.w64 &&
               av2.isAppOfArity ``List.cons 3 && getNat? (av2.getArg! 1) == some 0 &&
               (av2.getArg! 2).cleanupAnnotations.isAppOfArity ``List.nil 1 then
              return some (r.getArg! 2)
            return none
          let mkZext64 (x : Expr) := mkApp2 valIntC w64C (mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 32) (mkNatLit 64) x)
          -- Fast zero-WHNF specialized paths for dominant SHA-256 pure ops:
          let mut dispatched := false
          match varExprs, argElems, argPfs with
          | [], [], [] =>
            if pop.isAppOfArity ``ProofLib.V4.CorePureOp.const 2 &&
               (pop.getArg! 0).cleanupAnnotations.isConstOf ``ProofLib.V4.W.w32 then
              let c := pop.getArg! 1
              emit (mkApp2 valIntC w32C c) fun next =>
                mkAppN H.const32 #[c, rest, env0, P, next]
              dispatched := true
          | [i0], [v0], [h0] =>
            let v0c := v0.cleanupAnnotations
            if v0c.isAppOfArity ``ProofLib.V4.Val.int 2 then
              let w0 := (v0c.getArg! 0).cleanupAnnotations; let x0 := (v0c.getArg! 1).cleanupAnnotations
              if pop.isAppOfArity ``ProofLib.V4.CorePureOp.trunc 2 &&
                 (pop.getArg! 0).cleanupAnnotations.isConstOf ``ProofLib.V4.W.w64 &&
                 (pop.getArg! 1).cleanupAnnotations.isConstOf ``ProofLib.V4.W.w32 &&
                 w0.isConstOf ``ProofLib.V4.W.w64 &&
                 x0.isAppOfArity ``BitVec.zeroExtend 3 && getNat? (x0.getArg! 0) == some 32 then
                let y := x0.getArg! 2
                let valY := mkApp2 valIntC w32C y
                if (← postFoldVal valY hblock).isNone then
                  -- Try fusing a second consecutive `trunc .w64 .w32` reading from `env0` (`i1 + 1` in `y :: env0`)
                  let r := stripLets rest
                  if r.isAppOfArity ``List.cons 3 then
                    let op2 := (r.getArg! 1).cleanupAnnotations; let rest2 := r.getArg! 2
                    if op2.isAppOfArity ``ProofLib.V4.Op.pure 2 then
                      let p2 := (op2.getArg! 0).cleanupAnnotations; let av2 := (op2.getArg! 1).cleanupAnnotations
                      if p2.isAppOfArity ``ProofLib.V4.CorePureOp.trunc 2 &&
                         (p2.getArg! 0).cleanupAnnotations.isConstOf ``ProofLib.V4.W.w64 &&
                         (p2.getArg! 1).cleanupAnnotations.isConstOf ``ProofLib.V4.W.w32 &&
                         av2.isAppOfArity ``List.cons 3 && (av2.getArg! 2).cleanupAnnotations.isAppOfArity ``List.nil 1 then
                        if let some k2 := getNat? (av2.getArg! 1) then
                          if k2 >= 1 then
                            let i1E := mkNatLit (k2 - 1)
                            let (v1, h1) ← getEnvPf env0 i1E
                            let v1c := v1.cleanupAnnotations
                            if v1c.isAppOfArity ``ProofLib.V4.Val.int 2 &&
                               (v1c.getArg! 0).cleanupAnnotations.isConstOf ``ProofLib.V4.W.w64 then
                              let x1 := (v1c.getArg! 1).cleanupAnnotations
                              if x1.isAppOfArity ``BitVec.zeroExtend 3 && getNat? (x1.getArg! 0) == some 32 then
                                let y1 := x1.getArg! 2
                                let valY1 := mkApp2 valIntC w32C y1
                                if (← postFoldVal valY1 hblock).isNone then
                                  emit2 rest2 valY valY1 fun next =>
                                    mkAppN H.trunc2Zext64 #[i0, i1E, rest2, env0, y, y1, P, h0, h1, next]
                                  dispatched := true
                  if !dispatched then
                    emit valY fun next =>
                      mkAppN H.trunc32Zext64 #[i0, rest, env0, y, P, h0, next]
                    dispatched := true
              else if pop.isAppOfArity ``ProofLib.V4.CorePureOp.zext 2 &&
                 (pop.getArg! 0).cleanupAnnotations.isConstOf ``ProofLib.V4.W.w32 &&
                 (pop.getArg! 1).cleanupAnnotations.isConstOf ``ProofLib.V4.W.w64 &&
                 w0.isConstOf ``ProofLib.V4.W.w32 then
                let z := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 32) (mkNatLit 64) x0
                let valZ := mkApp2 valIntC w64C z
                emit valZ fun next =>
                  mkAppN H.zext32_64 #[i0, rest, env0, x0, P, h0, next]
                dispatched := true
              else if pop.isAppOfArity ``ProofLib.V4.CorePureOp.un 2 &&
                 (pop.getArg! 0).cleanupAnnotations.isConstOf ``ProofLib.V4.UnOp.not &&
                 (pop.getArg! 1).cleanupAnnotations.isConstOf ``ProofLib.V4.W.w32 &&
                 w0.isConstOf ``ProofLib.V4.W.w32 && (getBvLit? 32 x0).isNone then
                let nx ← mkAppM ``Complement.complement #[x0]
                let valN := mkApp2 valIntC w32C nx
                emit valN fun next =>
                  mkAppN H.not32 #[i0, rest, env0, x0, P, h0, next]
                dispatched := true
          | [i0, i1], [v0, v1], [h0, h1] =>
            let v0c := v0.cleanupAnnotations; let v1c := v1.cleanupAnnotations
            if pop.isAppOfArity ``ProofLib.V4.CorePureOp.bin 2 &&
               (pop.getArg! 1).cleanupAnnotations.isConstOf ``ProofLib.V4.W.w32 &&
               v0c.isAppOfArity ``ProofLib.V4.Val.int 2 && (v0c.getArg! 0).cleanupAnnotations.isConstOf ``ProofLib.V4.W.w32 &&
               v1c.isAppOfArity ``ProofLib.V4.Val.int 2 && (v1c.getArg! 0).cleanupAnnotations.isConstOf ``ProofLib.V4.W.w32 then
              let bop := (pop.getArg! 0).cleanupAnnotations
              let a := v0c.getArg! 1; let b := v1c.getArg! 1
              let emitBin (res : Expr) (hPlain hZext : Expr) : TacticM Unit := do
                match nextZext0? with
                | some rest2 =>
                  emit2 rest2 (mkApp2 valIntC w32C res) (mkZext64 res) fun next =>
                    mkAppN hZext #[i0, i1, rest2, env0, a, b, P, h0, h1, next]
                | none =>
                  emit (mkApp2 valIntC w32C res) fun next =>
                    mkAppN hPlain #[i0, i1, rest, env0, a, b, P, h0, h1, next]
              if bop.isConstOf ``ProofLib.V4.BinOp.add then
                let sumE ← mkAppM ``HAdd.hAdd #[a, b]
                if let some (r, hEq) ← tryFoldAdd32 a b sumE then
                  match nextZext0? with
                  | some rest2 =>
                    emit2 rest2 (mkApp2 valIntC w32C r) (mkZext64 r) fun next =>
                      mkAppN H.add32FoldZext #[i0, i1, rest2, env0, a, b, r, P, h0, h1, hEq, next]
                  | none =>
                    emit (mkApp2 valIntC w32C r) fun next =>
                      mkAppN H.add32Fold #[i0, i1, rest, env0, a, b, r, P, h0, h1, hEq, next]
                  dispatched := true
                else if ((getBvLit? 32 a).isNone && (getBvLit? 32 b).isNone) ||
                    (((getBvLit? 32 a).isNone || (getBvLit? 32 b).isNone) &&
                     getBvLit? 32 a != some 0 && getBvLit? 32 b != some 0 && !a.cleanupAnnotations.isAppOfArity ``HAdd.hAdd 6) then
                  emitBin sumE H.add32 H.add32Zext
                  dispatched := true
              else if bop.isConstOf ``ProofLib.V4.BinOp.xor && getBvLit? 32 a != some 0 && getBvLit? 32 b != some 0 &&
                 ((getBvLit? 32 a).isNone || (getBvLit? 32 b).isNone) then
                emitBin (← mkAppM ``HXor.hXor #[a, b]) H.xor32 H.xor32Zext
                dispatched := true
              else if bop.isConstOf ``ProofLib.V4.BinOp.and && getBvLit? 32 a != some 0 && getBvLit? 32 b != some 0 &&
                 ((getBvLit? 32 a).isNone || (getBvLit? 32 b).isNone) then
                emitBin (← mkAppM ``HAnd.hAnd #[a, b]) H.and32 H.and32Zext
                dispatched := true
              else if bop.isConstOf ``ProofLib.V4.BinOp.or && getBvLit? 32 a != some 0 && getBvLit? 32 b != some 0 &&
                 ((getBvLit? 32 a).isNone || (getBvLit? 32 b).isNone) then
                emitBin (← mkAppM ``HOr.hOr #[a, b]) H.or32 H.or32Zext
                dispatched := true
              else if bop.isConstOf ``ProofLib.V4.BinOp.lshr then
                if let some kb := getBvLit? 32 b then
                  if (getBvLit? 32 a).isNone && kb < 32 then
                    let sE := mkNatLit kb
                    let res ← mkAppM ``HShiftRight.hShiftRight #[a, sE]
                    emit (mkApp2 valIntC w32C res) fun next =>
                      mkAppN H.lshr32 #[i0, i1, rest, env0, a, b, sE, P, h0, h1, mkApp natRflC sE, next]
                    dispatched := true
              else if bop.isConstOf ``ProofLib.V4.BinOp.ror then
                if let some kb := getBvLit? 32 b then
                  if (getBvLit? 32 a).isNone && kb < 32 &&
                     kb != 11 && kb != 13 && kb != 18 && kb != 19 then
                    let sE := mkNatLit kb
                    let res := mkApp3 (mkConst ``BitVec.rotateRight) (mkNatLit 32) a sE
                    emit (mkApp2 valIntC w32C res) fun next =>
                      mkAppN H.ror32 #[i0, i1, rest, env0, a, b, sE, P, h0, h1, mkApp natRflC sE, next]
                    dispatched := true
          | _, _, _ => pure ()
          if !dispatched then
            let (val0, hEval0) ← ProofLib.Core.V5.evalCorePureOpSafe H.symAddr ab H.tlsBase pop argElems
            let fold? ← postFoldVal val0 hblock
            match varExprs, argElems, argPfs, fold? with
            | [], [], [], none =>
              emit val0 fun next => mkAppN H.pure0Eq #[pop, rest, env0, val0, P, hEval0, next]
            | [i0], [v0], [h0], none =>
              emit val0 fun next => mkAppN H.pure1Eq #[pop, i0, rest, env0, v0, val0, P, h0, hEval0, next]
            | [i0], [v0], [h0], some (rhsPayload, hFold, true) =>
              emit (mkApp2 valIntC w32C rhsPayload) fun next =>
                mkAppN H.pure1Fold32 #[pop, i0, rest, env0, v0, val0.cleanupAnnotations.getArg! 1, rhsPayload, P, h0, hEval0, hFold, next]
            | [i0, i1], [v0, v1], [h0, h1], none =>
              emit val0 fun next => mkAppN H.pure2Eq #[pop, i0, i1, rest, env0, v0, v1, val0, P, h0, h1, hEval0, next]
            | [i0, i1], [v0, v1], [h0, h1], some (rhsPayload, hFold, true) =>
              emit (mkApp2 valIntC w32C rhsPayload) fun next =>
                mkAppN H.pure2Fold32 #[pop, i0, i1, rest, env0, v0, v1, val0.cleanupAnnotations.getArg! 1, rhsPayload, P, h0, h1, hEval0, hFold, next]
            | [i0, i1], [v0, v1], [h0, h1], some (rhsPayload, hFold, false) =>
              emit (mkApp2 valIntC w64C rhsPayload) fun next =>
                mkAppN H.pure2Fold64 #[pop, i0, i1, rest, env0, v0, v1, val0.cleanupAnnotations.getArg! 1, rhsPayload, P, h0, h1, hEval0, hFold, next]
            | _, _, _, _ => throwError "v5_hacl: unsupported pure arity {varExprs.length} for {pop}"
          opsInChunk := opsInChunk + 1
        else
          stepV5Mem H.prog arch envCtx cfg ab onExit op rest env0 P k g envCache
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
