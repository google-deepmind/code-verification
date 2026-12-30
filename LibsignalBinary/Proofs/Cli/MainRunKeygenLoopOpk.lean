/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.V5
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
import VerifiedLibraries.Mallocng
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.KeygenPlacement
import LibsignalBinary.Proofs.Cli.KeygenPoolDefs
import LibsignalBinary.Proofs.Cli.MainRun1b
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Common.FastSep
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `libsignal_cli::run` `Call::Keygen` Loop Body — OPK Half (`Cli.MainRunKeygenLoopOpk`)

ProofLib V5 proof of the first half of the `for i in 1..=n` loop body (`B195` → `B196` → `B197`,
`cliRunAtom + 0x1c70..+0x1cd8`): `KeyPair::generate` → `PreKeyRecord::new` →
`OneTimePreKeyFiles::save` → `PublicFiles::one_time_pre_key`, preserving `PreKeyRecordOwn` live at
`ab 0 + 0x380` into `KeygenMidLoopInv`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunKeygenLoopOpk
open scoped LibsignalBinary.Proofs.Common.FastSep
open scoped LibsignalBinary.Proofs.Common.IpmBalance

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails GName
  emp ptsTo ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_mono
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val wpOps)
open VerifiedLibraries.Mallocng (MallocngBlock)
open CryptoGames.LibsignalSession (KeyPair)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word KeyPairAt PublicKeyAt PrivateKeyAt PreKeyRecordOwn ResultNeg2AnyErrOwn
)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  preKeyRecordNewSym PREKEY_NEW_POOL_PHYS PREKEY_NEW_POOL_SLOTS6400
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (DirOwn StoresOwn)
open LibsignalBinary.Proofs.Cli.StoresDefs (oneTimePreKeysDirBytes dirUpsert_length_le)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (
  cliOneTimePreKeyFilesSaveAtom cliPublicFilesOneTimePreKeyAtom
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  ITER_POOL_PHYS ITER_POOL_SLOTS6400 DECIMAL_POOL_PHYS DECIMAL_POOL_SLOTS6400
  dirPutStringPoolPhys dirPutStringPoolSlots6400 pathPoolPhys pathPoolSlots6400
)
open LibsignalBinary.Proofs.Cli.MainRun1a (
  runSymAddr runWpBlock runWpOps RunAbOk runRegsOfGprs runRegsOfSret
  run_wp_abi_0 run_wp_abi_1 run_wp_abi_sret
)
open LibsignalBinary.Proofs.Cli.MainRun1b (
  sepExists_l pure_l bupd_elim_l bupd_merge
  elimBupd_runWpOps_of_pureThenBupd elimBupd_runWpBlock_of_head_ok
  bupd_forget_bytes bupd_forget_u64
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  keygenCoinsOff keygenCurveKeyPair tapeSliceVec
  keygenStoresAfterPrelude keygenStepOpkStores keygenStepKyberStores keygenStoresPrefix
  opkSavePoolPhys opkSavePoolSlots6400 pubOpkPoolPhys pubOpkPoolSlots6400
  KeygenRunDeps KeygenEpilogueFrame KeygenLoopScratch KeygenPreludeLiveFrame
  KeygenLoopInv KeygenMidLoopInv
)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  rINvMsa_NtCsam87zzszM7h_14libsignal_core5curveNtB6_7KeyPair8generateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsECs1I412x8Eqqt_13libsignal_cliAtom
)

private theorem keygenCurveKeyPair_drop (tape : List (BitVec 8)) (off : Nat) :
    keygenCurveKeyPair (tape.drop off) 0 = keygenCurveKeyPair tape off := by
  simp only [keygenCurveKeyPair, tapeSliceVec, List.drop_zero]

private theorem tape_take_min_append (tape : List (BitVec 8)) (off : Nat) :
    tape.take (Nat.min off tape.length) ++
      (tape.drop off).take (Nat.min (tape.drop off).length 32) =
      tape.take (Nat.min (off + 32) tape.length) := by
  simpa [Nat.min_comm] using LibsignalBinary.Proofs.Cli.Coins.tape_take_min_append tape off 32

private theorem tape_drop_min_32 (tape : List (BitVec 8)) (off : Nat) :
    (tape.drop off).drop (Nat.min (tape.drop off).length 32) = tape.drop (off + 32) := by
  rw [List.drop_drop]
  simp only [Nat.min_def]
  split
  · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp at *; omega)]
  · rfl

private theorem min_add_min_drop (len off : Nat) :
    Nat.min off len + Nat.min (len - off) 32 = Nat.min (off + 32) len := by
  simp only [Nat.min_def]; split <;> split <;> split <;> omega

private theorem bupd_forget_keyPairAt (ptr : BitVec 64) (kp : KeyPair) :
    KeyPairAt ptr .full kp ⊢ |==> ptsToUninit ptr 64 := by
  dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]
  simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜(ptr + 32#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
      (ptsTo ptr .full kp.publicKey.bytes.toList ∗
       ptsTo (ptr + 32#64) .full kp.privateKey.bytes.toList)) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  have h1 := bupd_forget_bytes ptr kp.publicKey.bytes.toList (n := 32) (by simp)
  have h2 := bupd_forget_bytes (ptr + 32#64) kp.privateKey.bytes.toList (n := 32) (by simp)
  refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
  rw [ptsToUninit_add (addr := ptr) (m := 32) (n := 32) (by decide)]
  exact Entails.rfl

private theorem open_resUnit (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) :
    ResultNeg2AnyErrOwn block 0 (fun _ _ _ => emp) ptr .full (some ()) ⊢
      ∃ₛ pad : List (BitVec 8), ⌜pad.length = 40⌝ ∗
        ptsToU64 ptr .full resultOkNeg2Word ∗ ptsTo (ptr + 8#64) .full pad := by
  unfold ResultNeg2AnyErrOwn
  refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨_, _, hpad⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left hpad ?_
  dsimp only
  sep_perm

private theorem bupd_forget_resUnit (ptr : BitVec 64) {pad : List (BitVec 8)}
    (hpad : pad.length = 40) :
    (ptsToU64 ptr .full resultOkNeg2Word ∗ ptsTo (ptr + 8#64) .full pad) ⊢
      |==> ptsToUninit ptr 48 := by
  have h1 := bupd_forget_u64 ptr resultOkNeg2Word
  have h2 := bupd_forget_bytes (ptr + 8#64) pad hpad
  refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
  rw [ptsToUninit_add (addr := ptr) (m := 8) (n := 40) (by decide)]
  exact Entails.rfl

private theorem dirPutStringPoolPhys_le (len : Nat) :
    dirPutStringPoolPhys len ≤ 2 * (48 * Nat.max (2 * len) 4) + 24576 := by
  unfold dirPutStringPoolPhys LibsignalBinary.Proofs.Cli.ParseAlloc.rawVecGrowOneCap
  have h192 : poolAllocPhys 192 = 24960 := by decide
  have hge : 192 ≤ 48 * Nat.max (2 * len) 4 := by
    have : 4 ≤ Nat.max (2 * len) 4 := Nat.le_max_right _ _
    omega
  have hg : poolAllocPhys (48 * Nat.max (2 * len) 4) = 2 * (48 * Nat.max (2 * len) 4) + 24576 := by
    unfold poolAllocPhys
    simp only [show 48 * Nat.max (2 * len) 4 ≠ 0 by omega,
      show ¬ 48 * Nat.max (2 * len) 4 ≤ 126 by omega, ↓reduceIte]
  dsimp only
  rw [h192, hg]
  exact Nat.max_le.mpr ⟨by omega, Nat.le_refl _⟩

private theorem dirPutStringPoolSlots6400_le (len : Nat) :
    dirPutStringPoolSlots6400 len = 25600 := by
  unfold dirPutStringPoolSlots6400 LibsignalBinary.Proofs.Cli.ParseAlloc.rawVecGrowOneCap
  have h192 : poolAllocSlots6400 192 = 25600 := by decide
  have hge : 192 ≤ 48 * Nat.max (2 * len) 4 := by
    have : 4 ≤ Nat.max (2 * len) 4 := Nat.le_max_right _ _
    omega
  have hg : poolAllocSlots6400 (48 * Nat.max (2 * len) 4) = 25600 := by
    unfold poolAllocSlots6400
    simp only [show 48 * Nat.max (2 * len) 4 ≠ 0 by omega,
      show ¬ 48 * Nat.max (2 * len) 4 ≤ 64 by omega,
      show ¬ 48 * Nat.max (2 * len) 4 ≤ 108 by omega,
      show ¬ 48 * Nat.max (2 * len) 4 ≤ 126 by omega, ↓reduceIte]
  dsimp only
  rw [h192, hg]; rfl

private theorem opk_pool_phys_budget {c1 c2 : Nat} (hc1 : c1 ≤ 100) (hc2 : c2 ≤ 204) :
    PREKEY_NEW_POOL_PHYS + opkSavePoolPhys 33 32 c1 + pubOpkPoolPhys c2 ≤ 130000 := by
  unfold PREKEY_NEW_POOL_PHYS opkSavePoolPhys pubOpkPoolPhys DECIMAL_POOL_PHYS
  have hp97 : poolAllocPhys (33 + 32 + 32) = 384 := by decide
  have hp33 : poolAllocPhys 33 = 384 := by decide
  have hp37 : poolAllocPhys 37 = 384 := by decide
  have hpath : pathPoolPhys oneTimePreKeysDirBytes.length 10 = 768 := by decide
  have hd1 := dirPutStringPoolPhys_le c1
  have hd2 := dirPutStringPoolPhys_le c2
  have hm1 : Nat.max (2 * c1) 4 ≤ 200 := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm2 : Nat.max (2 * c2) 4 ≤ 408 := Nat.max_le.mpr ⟨by omega, by omega⟩
  rw [hp97, hp33, hp37, hpath]
  omega

private theorem opk_pool_slots_budget (c1 c2 : Nat) :
    PREKEY_NEW_POOL_SLOTS6400 + opkSavePoolSlots6400 33 32 c1 + pubOpkPoolSlots6400 c2 ≤ 65000 := by
  unfold PREKEY_NEW_POOL_SLOTS6400 opkSavePoolSlots6400 pubOpkPoolSlots6400
    DECIMAL_POOL_SLOTS6400
  have hs97 : poolAllocSlots6400 (33 + 32 + 32) = 550 := by decide
  have hs33 : poolAllocSlots6400 33 = 375 := by decide
  have hs37 : poolAllocSlots6400 37 = 375 := by decide
  have hpath : pathPoolSlots6400 oneTimePreKeysDirBytes.length 10 = 750 := by decide
  rw [hs97, hs33, hs37, hpath, dirPutStringPoolSlots6400_le c1, dirPutStringPoolSlots6400_le c2]
  omega

private theorem keygenStoresPrefix_lens (meName : List (BitVec 8)) (meDev : BitVec 8)
    (tape : List (BitVec 8)) :
    ∀ k : Nat,
      (keygenStoresPrefix meName meDev tape k).oneTime.length ≤ k ∧
      (keygenStoresPrefix meName meDev tape k).pubDir.length ≤ 4 + 2 * k
  | 0 => by
    simp [keygenStoresPrefix, keygenStoresAfterPrelude]
  | k + 1 => by
    have ⟨h1, h2⟩ := keygenStoresPrefix_lens meName meDev tape k
    simp only [keygenStoresPrefix, keygenStepKyberStores, keygenStepOpkStores]
    have h1' := dirUpsert_length_le (keygenStoresPrefix meName meDev tape k).oneTime
      (LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes (BitVec.ofNat 32 (k + 1)).toNat)
      (CryptoVerification.RecordCodecs.PreKeyRecordStructure.encode
        ⟨BitVec.ofNat 32 (k + 1),
          (keygenCurveKeyPair tape (keygenCoinsOff k)).publicKey.serialize,
          (keygenCurveKeyPair tape (keygenCoinsOff k)).privateKey.bytes.toList⟩)
    have h2a := dirUpsert_length_le (keygenStoresPrefix meName meDev tape k).pubDir
      (LibsignalBinary.Proofs.Cli.ExtDepsTypes.pathBytes oneTimePreKeysDirBytes
        (LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes (BitVec.ofNat 32 (k + 1)).toNat))
      (CryptoVerification.SignalSession.le32 (BitVec.ofNat 32 (k + 1)) ++
        (keygenCurveKeyPair tape (keygenCoinsOff k)).publicKey.serialize)
    have h2b := dirUpsert_length_le
      (LibsignalBinary.Proofs.Cli.StoresDefs.dirUpsert
        (keygenStoresPrefix meName meDev tape k).pubDir
        (LibsignalBinary.Proofs.Cli.ExtDepsTypes.pathBytes oneTimePreKeysDirBytes
          (LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes (BitVec.ofNat 32 (k + 1)).toNat))
        (CryptoVerification.SignalSession.le32 (BitVec.ofNat 32 (k + 1)) ++
          (keygenCurveKeyPair tape (keygenCoinsOff k)).publicKey.serialize))
      (LibsignalBinary.Proofs.Cli.ExtDepsTypes.pathBytes
        LibsignalBinary.Proofs.Cli.StoresDefs.oneTimeKyberDirBytes
        (LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes (BitVec.ofNat 32 (k + 2)).toNat))
      (CryptoVerification.SignalSession.le32 (BitVec.ofNat 32 (k + 2)) ++
        (LibsignalBinary.Proofs.Cli.MainRunKeygenBase.keygenKyberRecord
          (keygenCurveKeyPair tape 0).privateKey tape (BitVec.ofNat 32 (k + 2))
          (keygenCoinsOff k + 32) (keygenCoinsOff k + 288)).publicKey ++
        (LibsignalBinary.Proofs.Cli.MainRunKeygenBase.keygenKyberRecord
          (keygenCurveKeyPair tape 0).privateKey tape (BitVec.ofNat 32 (k + 2))
          (keygenCoinsOff k + 32) (keygenCoinsOff k + 288)).signature)
    exact ⟨by omega, by omega⟩

private theorem select_cinc_lo_tr32 {k n : Nat} (hk : k < n) (hn : n ≤ 100)
    {w8 w22 : BitVec 64}
    (hw8 : w8.truncate 32 = BitVec.ofNat 32 n)
    (hw22 : w22.truncate 32 = BitVec.ofNat 32 (k + 1)) :
    (BitVec.zeroExtend 64
      (if (w8.truncate 32).ule (w22.truncate 32) = true then w22.truncate 32
       else w22.truncate 32 + 1#32)).truncate 32 =
      BitVec.ofNat 32 (if k + 1 < n then k + 2 else k + 1) := by
  rw [hw8, hw22]
  have hule : (BitVec.ofNat 32 n).ule (BitVec.ofNat 32 (k + 1)) = decide (n ≤ k + 1) := by
    simp only [BitVec.ule, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show k + 1 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]
  rw [hule]
  by_cases hlt : k + 1 < n
  · have hnot : ¬ (n ≤ k + 1) := by omega
    simp only [hlt, hnot, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · have hle : n ≤ k + 1 := by omega
    simp only [hlt, hle, decide_true, ↓reduceIte]; bv_omega

private theorem zext64_or0_tr32 {w22 : BitVec 64} {k : Nat}
    (hw22 : w22.truncate 32 = BitVec.ofNat 32 (k + 1)) :
    (BitVec.zeroExtend 64 (0#32 ||| w22.truncate 32)).truncate 32 = BitVec.ofNat 32 (k + 1) := by
  rw [hw22, BitVec.zero_or]; bv_omega

/-- First half of one `Call::Keygen` loop iteration (`B195` → `B196` → `B197`,
`cliRunAtom + 0x1c70..+0x1cd8`): transitions `KeygenLoopInv` to `KeygenMidLoopInv` with
`PreKeyRecordOwn` kept live at `ab 0 + 0x380`. -/
theorem run_keygen_loop_opk_b195_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (inv : KeygenLoopInv pl γ)
    (w8 w22 x26 x27 : BitVec 64) (F : SepProp)
    (hAb : RunAbOk maxCallee ab)
    (hSpF : inv.spF = ab 0)
    (hStack : 32768 ≤ maxCallee)
    (hw8 : w8.truncate 32 = BitVec.ofNat 32 inv.n)
    (hw22 : w22.truncate 32 = BitVec.ofNat 32 (inv.k + 1))
    (hContBupd : ∀ w21 : BitVec 64,
      AtomSep.IPM.ElimBupd (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 197
        ([inv.storesPtr, w21, x26, x27, inv.x23Val, inv.fp, inv.x28Val, w22].map (Val.int .w64))))
    (hCont : ∀ (mid : KeygenMidLoopInv pl γ) (w21 : BitVec 64),
      mid.base = inv →
      w21.truncate 32 = BitVec.ofNat 32 (if inv.k + 1 < inv.n then inv.k + 2 else inv.k + 1) →
      (mid.sepProp ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 197
          ([inv.storesPtr, w21, x26, x27, inv.x23Val, inv.fp, inv.x28Val, w22].map (Val.int .w64))) :
    (inv.sepProp ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 195
        ([w8, inv.storesPtr, x26, x27, inv.x23Val, inv.fp, inv.x28Val, w22].map (Val.int .w64)) := by
  have hsp_bnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hsp_al : (ab 0).toNat % 16 = 0 := hAb.2.2.1
  set st := keygenStoresPrefix inv.meName inv.meDev inv.tape inv.k
  have h_st_lens : st.oneTime.length ≤ 100 ∧ st.pubDir.length ≤ 204 := by
    have ⟨h1, h2⟩ := keygenStoresPrefix_lens inv.meName inv.meDev inv.tape inv.k
    have := inv.hk_lt; have := inv.hn_le
    dsimp only [st]; exact ⟨by omega, by omega⟩
  have h4d0_bnd : (ab 0 + 1232#64).toNat + 64 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; change ((ab 0).toNat + 1232) % 2 ^ 64 + 64 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h380_bnd : (ab 0 + 896#64).toNat + 56 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]; change ((ab 0).toNat + 896) % 2 ^ 64 + 56 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h1750_toNat : (ab 0 + 5968#64).toNat = (ab 0).toNat + 5968 := by
    rw [BitVec.toNat_add]; change ((ab 0).toNat + 5968) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have h1750_bnd : (ab 0 + 5968#64).toNat + 48 ≤ 2 ^ 64 := by rw [h1750_toNat]; omega
  set off := keygenCoinsOff inv.k
  set opkId := BitVec.ofNat 32 (inv.k + 1)
  set opkKp := keygenCurveKeyPair inv.tape off
  have hpub_len : opkKp.publicKey.serialize.length = 33 := by
    simp [CryptoGames.LibsignalSession.PublicKey.serialize]
  have hpriv_len : opkKp.privateKey.bytes.toList.length = 32 := by simp
  have hphys_b := opk_pool_phys_budget h_st_lens.1 h_st_lens.2
  have hslots_b := opk_pool_slots_budget st.oneTime.length st.pubDir.length
  have hphys_iter : 600000 ≤ inv.remPhys0 - inv.k * ITER_POOL_PHYS := by
    have := inv.hphys_rem; have := inv.hk_lt; unfold ITER_POOL_PHYS at *; omega
  have hslots_iter : 420000 ≤ inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400 := by
    have := inv.hslots_rem; have := inv.hk_lt; unfold ITER_POOL_SLOTS6400 at *; omega
  have hpre_opk_phys :
      opkSavePoolPhys opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length ≤
        inv.remPhys0 - inv.k * ITER_POOL_PHYS - PREKEY_NEW_POOL_PHYS := by
    rw [hpub_len, hpriv_len]; omega
  have hpre_opk_slots :
      opkSavePoolSlots6400 opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length ≤
        inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400 - PREKEY_NEW_POOL_SLOTS6400 := by
    rw [hpub_len, hpriv_len]; omega
  have hpre_pub_phys :
      pubOpkPoolPhys st.pubDir.length ≤
        inv.remPhys0 - inv.k * ITER_POOL_PHYS - PREKEY_NEW_POOL_PHYS -
          opkSavePoolPhys opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length := by
    rw [hpub_len, hpriv_len]; omega
  have hpre_pub_slots :
      pubOpkPoolSlots6400 st.pubDir.length ≤
        inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400 - PREKEY_NEW_POOL_SLOTS6400 -
          opkSavePoolSlots6400 opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length := by
    rw [hpub_len, hpriv_len]; omega
  have hpre_lens_bnd : opkKp.publicKey.serialize.length + opkKp.privateKey.bytes.toList.length + 32 ≤ 2 ^ 30 := by
    omega
  -- Split `inv.sepProp` buffers at `ab 0 + 0x4d0` (`1232`) and `ab 0 + 0x1750` (`5968`)
  -- and bundle all untouched frame atoms into `F0` so every `sep_perm` touches <= 8 atoms.
  dsimp only [KeygenLoopInv.sepProp, KeygenEpilogueFrame, StoresOwn]
  rw [hSpF]
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜inv.storesPtr.toNat + 320 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hstores_bnd => ?_
  rw [ptsToUninit_add (addr := ab 0 + 0x4d0#64) (m := 64) (n := 4672) (by decide),
      ptsToUninit_add (addr := ab 0 + 0x1750#64) (m := 48) (n := 3120) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  set F0 : SepProp :=
    (if inv.n = 0 then ptsToUninit (ab 0 + 0x30#64) 8 else ptsToU64 (ab 0 + 0x30#64) .full inv.storesPtr) ∗
    AtomSep.ptsToU32 (ab 0 + 0x1c8#64) .full (BitVec.ofNat 32 inv.n) ∗
    LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyPairAt (ab 0 + 0x220#64) .full
      ⟨(keygenCurveKeyPair inv.tape 0).publicKey⟩ (keygenCurveKeyPair inv.tape 0).privateKey ∗
    ptsToUninit (ab 0 + 0x3b8#64) 32 ∗
    ptsToUninit (ab 0 + 1296#64) 4672 ∗
    ptsToUninit (ab 0 + 6016#64) 3120 ∗
    ptsToUninit (ab 0 + 0x23b0#64) 1568 ∗
    KeygenPreludeLiveFrame γ (ab 0) inv.sretPtr inv.tape inv.x23Val inv.x28Val ∗
    DirOwn (MallocngBlock γ) inv.storesPtr 1#64 0 .full st.identityOwn ∗
    DirOwn (MallocngBlock γ) (inv.storesPtr + 40#64)
      (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full st.identityPeers ∗
    DirOwn (MallocngBlock γ) (inv.storesPtr + 80#64)
      (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
    DirOwn (MallocngBlock γ) (inv.storesPtr + 120#64)
      (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
    DirOwn (MallocngBlock γ) (inv.storesPtr + 160#64)
      (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
    DirOwn (MallocngBlock γ) (inv.storesPtr + 240#64)
      (pl.atomAddr LibsignalBinary.Generated.Cli.cst8Atom.id) 8 .full st.sessions ∗
    ptsTo inv.nextPtr inv.dqTape (inv.tape.take (Nat.min off inv.tape.length)) ∗
    LibsignalBinary.Proofs.Crypto.Sha2.Compress512.Sha512HwStorageInv pl ∗
    F
  refine Entails.trans (by dsimp only [F0]; sep_perm :
    _ ⊢ ptsToUninit (ab 0 + 896#64) 56 ∗
        ptsToUninit (ab 0 + 1232#64) 64 ∗
        ptsToUninit (ab 0 + 5968#64) 48 ∗
        DirOwn (MallocngBlock γ) (inv.storesPtr + 200#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
        DirOwn (MallocngBlock γ) (inv.storesPtr + 280#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir ∗
        CoinsState pl inv.dqTape (inv.nextPtr + BitVec.ofNat 64 (Nat.min off inv.tape.length)) (inv.tape.drop off) ∗
        DeserHeap0 γ pl inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
          (inv.remPhys0 - inv.k * ITER_POOL_PHYS) (inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400) ∗
        F0) ?_
  -- Enter `B195` and run 17 pure ops up to `Op.call 60` (`KeyPair::generate`)
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat prog_pure)
  -- Call 1 (`sym = 60, cc = 4, nA = 2, nR = 1`): `KeyPair::generate::<Coins>`
  have hAddr60 : runSymAddr pl 60 = pl.symAddr LibsignalBinary.Proofs.Cli.MainRunKeygenBase.curveKeyPairGenerateSym := by
    rw [deps.crypto.sym_keypair_generate]
    exact AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero pl _
  refine Entails.trans ?_
    (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [ab 0 + 1232#64, inv.fp - 17#64])
      (abi := LibsignalBinary.Proofs.Cli.MainRunKeygenBase.keyPairGenerateSpec pl
        (ab 0 + 1232#64) (inv.fp - 17#64)
        (inv.nextPtr + BitVec.ofNat 64 (Nat.min off inv.tape.length)) inv.dqTape (inv.tape.drop off))
      60 4 2 (by dsimp only [LibsignalBinary.Proofs.Cli.MainRunKeygenBase.keyPairGenerateSpec]; omega)
      (deps.crypto.key_pair_generate_ok (ab 0 + 1232#64) (inv.fp - 17#64)
        (inv.nextPtr + BitVec.ofNat 64 (Nat.min off inv.tape.length)) inv.dqTape (inv.tape.drop off))
      hAddr60 (by decide +kernel) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [LibsignalBinary.Proofs.Cli.MainRunKeygenBase.keyPairGenerateSpec, runRegsOfGprs,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 64 ∗
          CoinsState pl inv.dqTape (inv.nextPtr + BitVec.ofNat 64 (Nat.min off inv.tape.length)) (inv.tape.drop off)) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left ⟨rfl, rfl, h4d0_bnd⟩ Entails.rfl)
    (AtomSep.sepForall_intro fun _r60 => AtomSep.sepImp_intro ?_)
  rw [keygenCurveKeyPair_drop inv.tape off]
  -- 6 pure ops up to `Op.call 61` (`PreKeyRecord::new`)
  dsimp only [runWpOps]; v5_ipm_do (repeat prog_pure)
  -- Call 2 (`sym = 61, cc = 2, nA = 2` sret): `PreKeyRecord::new`
  have hAddr61 : runSymAddr pl 61 = pl.symAddr preKeyRecordNewSym := by
    exact AtomSep.ObjLink.LinkPlacement.resolveTarget_sym_zero pl _ _
  refine Entails.trans ?_
    (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (sretPtr := ab 0 + 896#64)
      (xs := [BitVec.zeroExtend 64 (w22.truncate 32), ab 0 + 1232#64])
      (abi := LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs.preKeyRecordNewDeserSpec γ pl
        (ab 0 + 896#64) (ab 0 + 1232#64) .full opkId opkKp
        inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
        (inv.remPhys0 - inv.k * ITER_POOL_PHYS) (inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400))
      61 2 2 (by dsimp only [LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs.preKeyRecordNewDeserSpec]; omega)
      (deps.proto.pre_key_record_new_ok (ab 0 + 896#64) (ab 0 + 1232#64) .full opkId opkKp
        inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
        (inv.remPhys0 - inv.k * ITER_POOL_PHYS) (inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400))
      hAddr61 (by decide +kernel) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs.preKeyRecordNewDeserSpec,
    runRegsOfSret, runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 896#64) 56 ∗ KeyPairAt (ab 0 + 1232#64) .full opkKp ∗
          DeserHeap0 γ pl inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
            (inv.remPhys0 - inv.k * ITER_POOL_PHYS) (inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400)) ∗ _) ?_
  refine sepConj_mono
    (pure_sepConj_intro_left ⟨rfl, by rw [hw22]; bv_omega, rfl, h380_bnd, by omega, by omega⟩ Entails.rfl)
    (AtomSep.sepImp_intro ?_)
  -- Forget `KeyPairAt (ab 0 + 1232#64)` back into `ptsToUninit (ab 0 + 1232#64) 64`
  refine Entails.trans (by sep_perm : _ ⊢ KeyPairAt (ab 0 + 1232#64) .full opkKp ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_keyPairAt (ab 0 + 1232#64) opkKp)) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
  -- 10 pure ops up to `Op.call 62` (`OneTimePreKeyFiles::save`)
  dsimp only [runWpOps]; v5_ipm_do (repeat prog_pure)
  -- Call 3 (`sym = 62, cc = 1, nA = 4, nR = 0`): `OneTimePreKeyFiles::save`
  have hAddr62 : runSymAddr pl 62 = pl.atomAddr cliOneTimePreKeyFilesSaveAtom.id :=
    AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero pl _
  refine Entails.trans ?_
    (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [ab 0 + 5968#64, inv.storesPtr + 200#64,
        BitVec.zeroExtend 64 (w22.truncate 32), ab 0 + 896#64])
      (abi := LibsignalBinary.Proofs.Cli.MainRunKeygenBase.cliOneTimePreKeyFilesSaveDeserSpec γ pl
        (ab 0 + 5968#64) (inv.storesPtr + 200#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) (ab 0 + 896#64)
        17 .full st.oneTime opkId opkId opkKp.publicKey.serialize opkKp.privateKey.bytes.toList
        inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
        (inv.remPhys0 - inv.k * ITER_POOL_PHYS - PREKEY_NEW_POOL_PHYS)
        (inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400 - PREKEY_NEW_POOL_SLOTS6400))
      62 1 4 (by dsimp only [LibsignalBinary.Proofs.Cli.MainRunKeygenBase.cliOneTimePreKeyFilesSaveDeserSpec]; omega)
      (deps.cli.opk_save_ok (ab 0 + 5968#64) (inv.storesPtr + 200#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) (ab 0 + 896#64)
        17 .full st.oneTime opkId opkId opkKp.publicKey.serialize opkKp.privateKey.bytes.toList
        inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
        (inv.remPhys0 - inv.k * ITER_POOL_PHYS - PREKEY_NEW_POOL_PHYS)
        (inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400 - PREKEY_NEW_POOL_SLOTS6400))
      hAddr62 (by decide +kernel) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [LibsignalBinary.Proofs.Cli.MainRunKeygenBase.cliOneTimePreKeyFilesSaveDeserSpec,
    runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 5968#64) 48 ∗
          DirOwn (MallocngBlock γ) (inv.storesPtr + 200#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
          PreKeyRecordOwn (MallocngBlock γ) (ab 0 + 896#64) .full
            opkKp.publicKey.serialize opkKp.privateKey.bytes.toList opkId ∗
          DeserHeap0 γ pl inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
            (inv.remPhys0 - inv.k * ITER_POOL_PHYS - PREKEY_NEW_POOL_PHYS)
            (inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400 - PREKEY_NEW_POOL_SLOTS6400)) ∗ _) ?_
  refine sepConj_mono
    (pure_sepConj_intro_left
      ⟨rfl, rfl, by rw [hw22]; bv_omega, rfl, h1750_bnd, by omega, hpre_lens_bnd,
        hpre_opk_phys, hpre_opk_slots⟩ Entails.rfl)
    (AtomSep.sepImp_intro ?_)
  -- Open `ResultNeg2AnyErrOwn` at `ab 0 + 5968#64` to expose `ptsToU64 (ab 0 + 5968#64) .full resultOkNeg2Word`
  refine Entails.trans (by sep_perm :
    _ ⊢ ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) (ab 0 + 5968#64) .full (some ()) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (open_resUnit (MallocngBlock γ) (ab 0 + 5968#64))) ?_
  refine sepExists_l fun pad1 => pure_l fun hpad1 => ?_
  -- Load discriminant and take `B196` branch (`resultOkNeg2Word + 2 = 0`)
  dsimp only [runWpOps]; v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  have hOk1 : (!(resultOkNeg2Word + 2#64 == 0#64)) = false := by decide
  simp only [hOk1, Bool.false_eq_true, ↓reduceIte]
  -- Forget `ResultNeg2AnyErrOwn` at `ab 0 + 5968#64` before `B196`
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full resultOkNeg2Word ∗ ptsTo (ab 0 + 5976#64) .full pad1) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using bupd_forget_resUnit (ab 0 + 5968#64) hpad1)) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 196 (by decide) _) ?_
  -- Enter `B196`: 6 pure ops up to `Op.call 63` (`PublicFiles::one_time_pre_key`)
  prog_enter
  v5_ipm_do (repeat prog_pure)
  -- Call 4 (`sym = 63, cc = 5, nA = 3, nR = 0`): `PublicFiles::one_time_pre_key`
  have hAddr63 : runSymAddr pl 63 = pl.atomAddr cliPublicFilesOneTimePreKeyAtom.id :=
    AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero pl _
  refine Entails.trans ?_
    (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [ab 0 + 5968#64, inv.storesPtr + 280#64, ab 0 + 896#64])
      (abi := LibsignalBinary.Proofs.Cli.MainRunKeygenBase.cliPublicFilesOneTimePreKeyDeserSpec γ pl
        (ab 0 + 5968#64) (inv.storesPtr + 280#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) (ab 0 + 896#64)
        6 .full st.pubDir opkKp.publicKey opkKp.privateKey.bytes.toList opkId
        inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
        (inv.remPhys0 - inv.k * ITER_POOL_PHYS - PREKEY_NEW_POOL_PHYS -
          opkSavePoolPhys opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length)
        (inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400 - PREKEY_NEW_POOL_SLOTS6400 -
          opkSavePoolSlots6400 opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length))
      63 5 3 (by dsimp only [LibsignalBinary.Proofs.Cli.MainRunKeygenBase.cliPublicFilesOneTimePreKeyDeserSpec]; omega)
      (deps.cli.pub_one_time_pre_key_ok (ab 0 + 5968#64) (inv.storesPtr + 280#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) (ab 0 + 896#64)
        6 .full st.pubDir opkKp.publicKey opkKp.privateKey.bytes.toList opkId
        inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
        (inv.remPhys0 - inv.k * ITER_POOL_PHYS - PREKEY_NEW_POOL_PHYS -
          opkSavePoolPhys opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length)
        (inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400 - PREKEY_NEW_POOL_SLOTS6400 -
          opkSavePoolSlots6400 opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length))
      hAddr63 (by decide +kernel) rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [LibsignalBinary.Proofs.Cli.MainRunKeygenBase.cliPublicFilesOneTimePreKeyDeserSpec,
    runRegsOfGprs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 5968#64) 48 ∗
          DirOwn (MallocngBlock γ) (inv.storesPtr + 280#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir ∗
          PreKeyRecordOwn (MallocngBlock γ) (ab 0 + 896#64) .full
            opkKp.publicKey.serialize opkKp.privateKey.bytes.toList opkId ∗
          DeserHeap0 γ pl inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
            (inv.remPhys0 - inv.k * ITER_POOL_PHYS - PREKEY_NEW_POOL_PHYS -
              opkSavePoolPhys opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length)
            (inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400 - PREKEY_NEW_POOL_SLOTS6400 -
              opkSavePoolSlots6400 opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length)) ∗ _) ?_
  refine sepConj_mono
    (pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, h1750_bnd, by omega, hpre_pub_phys, hpre_pub_slots⟩ Entails.rfl)
    (AtomSep.sepImp_intro ?_)
  -- Open `ResultNeg2AnyErrOwn` at `ab 0 + 5968#64`
  refine Entails.trans (by sep_perm :
    _ ⊢ ResultNeg2AnyErrOwn (MallocngBlock γ) 0 (fun _ _ _ => emp) (ab 0 + 5968#64) .full (some ()) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (open_resUnit (MallocngBlock γ) (ab 0 + 5968#64))) ?_
  refine sepExists_l fun pad2 => pure_l fun hpad2 => ?_
  -- Load discriminant and take `B197` branch
  dsimp only [runWpOps]; v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  simp only [hOk1, Bool.false_eq_true, ↓reduceIte]
  -- Forget `ResultNeg2AnyErrOwn` at `ab 0 + 5968#64` and merge uninit chunks
  let w21 : BitVec 64 := BitVec.zeroExtend 64
    (if (w8.truncate 32).ule (w22.truncate 32) = true then w22.truncate 32 else w22.truncate 32 + 1#32)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full resultOkNeg2Word ∗ ptsTo (ab 0 + 5976#64) .full pad2) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using bupd_forget_resUnit (ab 0 + 5968#64) hpad2)) ?_
  refine @bupd_elim_l _ _ _ (hContBupd w21) ?_
  have hmerge4d0 : (ptsToUninit (ab 0 + 1232#64) 64 ∗ ptsToUninit (ab 0 + 1296#64) 4672) =
      ptsToUninit (ab 0 + 1232#64) 4736 := by
    rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 64) (n := 4672) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hmerge1750 : (ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 6016#64) 3120) =
      ptsToUninit (ab 0 + 5968#64) 3168 := by
    rw [ptsToUninit_add (addr := ab 0 + 5968#64) (m := 48) (n := 3120) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Build `KeygenMidLoopInv` and join the consumed 32-byte coins prefix
  let remPhysMid :=
    inv.remPhys0 - inv.k * ITER_POOL_PHYS - PREKEY_NEW_POOL_PHYS -
      opkSavePoolPhys opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length -
      pubOpkPoolPhys st.pubDir.length
  let remSlotsMid :=
    inv.remSlots0 - inv.k * ITER_POOL_SLOTS6400 - PREKEY_NEW_POOL_SLOTS6400 -
      opkSavePoolSlots6400 opkKp.publicKey.serialize.length opkKp.privateKey.bytes.toList.length st.oneTime.length -
      pubOpkPoolSlots6400 st.pubDir.length
  let mid : KeygenMidLoopInv pl γ :=
    { base := inv
      remPhysMid := remPhysMid
      remSlotsMid := remSlotsMid
      hphys_mid := by
        dsimp only [remPhysMid]
        rw [hpub_len, hpriv_len]
        have := inv.hphys_rem; have := inv.hk_lt; unfold ITER_POOL_PHYS at *; omega
      hslots_mid := by
        dsimp only [remSlotsMid]
        rw [hpub_len, hpriv_len]
        have := inv.hslots_rem; have := inv.hk_lt; unfold ITER_POOL_SLOTS6400 at *; omega }
  have hcoins_join :
      (ptsTo inv.nextPtr inv.dqTape (inv.tape.take (Nat.min off inv.tape.length)) ∗
        ptsTo (inv.nextPtr + BitVec.ofNat 64 (Nat.min off inv.tape.length)) inv.dqTape
          ((inv.tape.drop off).take (Nat.min (inv.tape.drop off).length 32))) =
      ptsTo inv.nextPtr inv.dqTape (inv.tape.take (Nat.min (off + 32) inv.tape.length)) := by
    have hlen_sum :
        (inv.tape.take (Nat.min off inv.tape.length)).length +
          ((inv.tape.drop off).take (Nat.min (inv.tape.drop off).length 32)).length ≤ 2 ^ 64 := by
      have hoff_le : off ≤ 452 + 352 * 100 := by
        dsimp only [off, keygenCoinsOff]; have := inv.hk_lt; have := inv.hn_le; omega
      have h1 : (inv.tape.take (Nat.min off inv.tape.length)).length ≤ off := by
        rw [List.length_take]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
      have h2 : ((inv.tape.drop off).take (Nat.min (inv.tape.drop off).length 32)).length ≤ 32 := by
        rw [List.length_take]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
      omega
    have hlen1 : (inv.tape.take (Nat.min off inv.tape.length)).length = Nat.min off inv.tape.length := by
      rw [List.length_take, Nat.min_eq_left (Nat.min_le_right _ _)]
    rw [← tape_take_min_append inv.tape off, ptsTo_append hlen_sum, hlen1]
  have hcoins_off :
      Nat.min off inv.tape.length + Nat.min (inv.tape.drop off).length 32 =
      Nat.min (off + 32) inv.tape.length := by
    rw [List.length_drop, min_add_min_drop]
  have hcoins_drop :
      (inv.tape.drop off).drop (Nat.min (inv.tape.drop off).length 32) = inv.tape.drop (off + 32) :=
    tape_drop_min_32 inv.tape off
  refine Entails.trans ?_
    (hCont mid w21 rfl (select_cinc_lo_tr32 inv.hk_lt inv.hn_le hw8 hw22))
  dsimp only [KeygenMidLoopInv.sepProp, keygenStepOpkStores, StoresOwn, mid, F0]
  rw [hSpF, BitVec.add_assoc, ← BitVec.ofNat_add, hcoins_off, hcoins_drop]
  simp only [show inv.n ≠ 0 by have := inv.hk_lt; omega, ↓reduceIte]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 64 ∗ ptsToUninit (ab 0 + 1296#64) 4672) ∗
        (ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 6016#64) 3120) ∗
        (ptsTo inv.nextPtr inv.dqTape (inv.tape.take (Nat.min off inv.tape.length)) ∗
          ptsTo (inv.nextPtr + BitVec.ofNat 64 (Nat.min off inv.tape.length)) inv.dqTape
            ((inv.tape.drop off).take (Nat.min (inv.tape.drop off).length 32))) ∗ _) ?_
  rw [hmerge4d0, hmerge1750, hcoins_join]
  exact Entails.trans (pure_sepConj_intro_left hstores_bnd Entails.rfl) (by sep_perm)

end LibsignalBinary.Proofs.Cli.MainRunKeygenLoopOpk
