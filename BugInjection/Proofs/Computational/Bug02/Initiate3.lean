/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Bug02.Initiate2
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import ProofLib.ABI.FrameAuto

/-!
# Mutated `libsignal_cli_handshake::initiate` Stage 3 (`+0x0b64..+0x12e4`) (`Bug02.Initiate3`)

Proves the straight-line happy path of `Bug02`'s mutated `initiate` from `+0x0b64` through
`1568`-byte `kpk` copy, 32 `coins_fill(4)` draws & `initKemCoins` packing, `kyber::encapsulate`,
`kem::Ciphertext::serialize`, `HandshakeKeys::derive`, `sendKp`, `RootKey::create_chain`,
`spqr_chain_params`, and `spqr::initial_state` (`Ok(pqState)`), arriving at `+0x12e4`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 200000

public section

namespace BugInjection.Proofs.Computational.Bug02.Initiate3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Qp Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepExists sepExists_intro sepExists_elim sepExists_mono
  sepExists_sepConj_left sepImp sepImp_intro pure_sepConj_elim_left ptsTo_append ptsToUninit_add
  ptsTo_halve ptsTo_agree
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own RustBoxSliceOwn PublicKeyAt PrivateKeyAt KeyPairAt ChainKeyAt
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length coinsFillSym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeyBundleData HandshakeKeysAt)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  kemCiphertextSerializeSym BoxSliceRegsOwn CreateChainResultOwn SpqrParamsOwn SpqrByteVecResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  kemCiphertextSerializeSpec kemCiphertextSerializeSpec_frameX16 kemCiphertextSerializeSpec_frameX30
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  handshakeKeysDeriveSpec_frameX16 handshakeKeysDeriveSpec_frameX30
  kyber1024EncapsulateSpec_frameX16 kyber1024EncapsulateSpec_frameX30
  rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  spqrChainParamsSpec_frameX16 spqrChainParamsSpec_frameX30
  spqrInitialStateRes spqrInitialStateSpec_frameX16 spqrInitialStateSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  SimdCsEq simdCsEq_v8_15 pure_eq_emp ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  SavedRegs96 split_ptsTo_word64 split_ptsTo_word128 reaches_materialize_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  initKeyPairFromRaw32 initKemCoins initKemCoins_length initBuildSecrets initSpqrParams
  coinsFillUninitDropSpec coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  clampScalar_toList_eq mallocPhysCost_le_of_le_1600 mallocSlotsCost_le_32
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  regs_eq_of_fields simdCsEq_of_cs reaches_pers_extract reaches_clean_ctx sepImp_mp_swap
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (drop_min_length_eq clampScalarBytes_split32)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2 (mk_lens reaches_mono_pre')
open BugInjection.Proofs.Computational.Bug02.Carve (bug02InitiateAtom)
open BugInjection.Proofs.Computational.Bug02.Initiate1 (
  Bug02InitiateEnv Bug02InitiateLocals Bug02WakerSlots
  bug02_cst8_off48_u64 bug02_memcpy_uninit_ok bug02_dealloc_ok
  bug02_coins_fill_uninit_drop_ok bug02_rust_no_alloc_shim_ok bug02_rust_alloc_ok
)
open BugInjection.Proofs.Computational.Bug02.Initiate2 (Bug02Params758)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  kemCiphertextSerializeSpec_frameX16 kemCiphertextSerializeSpec_frameX30
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
  handshakeKeysDeriveSpec_frameX16 handshakeKeysDeriveSpec_frameX30
  kyber1024EncapsulateSpec_frameX16 kyber1024EncapsulateSpec_frameX30
  rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  spqrChainParamsSpec_frameX16 spqrChainParamsSpec_frameX30
  spqrInitialStateSpec_frameX16 spqrInitialStateSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

@[local simp] private theorem readSlice_leBytes32_pair (a b : BitVec 32) :
    AtomSep.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8 = leBytes32 a ++ leBytes32 b := rfl
@[local simp] private theorem word32_leBytes32_pair_0 (a b : BitVec 32) :
    word32OfBytesLE (leBytes32 a ++ leBytes32 b) 0 = a := by simp
@[local simp] private theorem word32_leBytes32_pair_4 (a b : BitVec 32) :
    word32OfBytesLE (leBytes32 a ++ leBytes32 b) 4 = b := by simp
@[local simp] private theorem trunc8_zext64_32 (w : BitVec 32) :
    (w.zeroExtend 64).truncate 8 = w.truncate 8 := by ext i hi; simp [BitVec.truncate]
@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp
@[local simp] private theorem readSlice_leBytes64_pair_8 (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 8 8 = leBytes64 b := rfl

/-! ## 1. Shared Pure Helpers, Lenses, & Borrowed `Ciphertext::serialize` -/

section Private

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
  {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}

private theorem uninit_seg (a : BitVec 64) (ns : List Nat) {N : Nat}
    (hsum : listNatSum ns = N := by decide) (hb : listNatSum ns ≤ 2 ^ 64 := by decide) :
    ptsToUninit a N = UninitSegments a ns :=
  hsum ▸ ptsToUninit_eq_segments ns a hb

private def drawWord (tape1 : List (BitVec 8)) (k : Nat) : BitVec 32 :=
  word32OfBytesLE (coinsDraw (tape1.drop (4 * k)) 4).1 0

private def npAfter (np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat) : BitVec 64 :=
  np1 + BitVec.ofNat 64 (min tape1.length (4 * k))

private def coins4StepSpec (pl : LinkPlacement) (dqTape : Dfrac) (dstPtr np1 : BitVec 64)
    (tape1 : List (BitVec 8)) (k : Nat) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = dstPtr ∧ rb.x1 = 4#64 ∧ dstPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗
    ptsToU32 dstPtr .full 0#32 ∗ CoinsState pl dqTape (npAfter np1 tape1 k) (tape1.drop (4 * k))
  post := fun _ _ =>
    ptsToU32 dstPtr .full (drawWord tape1 k) ∗
    CoinsState pl dqTape (npAfter np1 tape1 (k + 1)) (tape1.drop (4 * (k + 1)))

private #derive_abi_frames coins4StepSpec

private theorem bug02_coins4_step_ok (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (dqTape : Dfrac) (dstPtr np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat) :
    AbiCallOk onExit (pl.symAddr coinsFillSym) ctx (coins4StepSpec pl dqTape dstPtr np1 tape1 k) := by
  have hraw := bug02_coins_fill_uninit_drop_ok env dqTape dstPtr (npAfter np1 tape1 k) 4 (tape1.drop (4 * k))
  intro rb cap hsp hcap; dsimp only [coins4StepSpec]; sym_open_inv as ⟨h0, h1, hb⟩
  refine reaches_forget_ptsTo_len (bs := leBytes32 0#32) dstPtr 4 rfl
    (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  have h1' : rb.x1.toNat = 4 := by rw [h1]; rfl
  have hp : ptsTo dstPtr .full (coinsDraw (tape1.drop (4 * k)) 4).1 =
      ptsToU32 dstPtr .full (drawWord tape1 k) := by
    dsimp only [ptsToU32, drawWord]
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := (coinsDraw (tape1.drop (4 * k)) 4).1) (off := 0)
        (by simp [coinsDraw_fst_length]),
      List.drop_zero, List.take_of_length_le (by simp [coinsDraw_fst_length])]
  have hc : CoinsState pl dqTape
      (npAfter np1 tape1 k + BitVec.ofNat 64 (min (tape1.drop (4 * k)).length 4))
      ((tape1.drop (4 * k)).drop (min (tape1.drop (4 * k)).length 4)) =
      CoinsState pl dqTape (npAfter np1 tape1 (k + 1)) (tape1.drop (4 * (k + 1))) := by
    rw [drop_min_length_eq, List.drop_drop, show 4 * k + 4 = 4 * (k + 1) by omega]
    have hmin : min tape1.length (4 * k) + min (tape1.drop (4 * k)).length 4 =
        min tape1.length (4 * (k + 1)) := by simp [List.length_drop]; omega
    have hnp : npAfter np1 tape1 k + BitVec.ofNat 64 (min (tape1.drop (4 * k)).length 4) =
        npAfter np1 tape1 (k + 1) := by dsimp only [npAfter]; rw [← hmin]; bv_omega
    rw [hnp]
  refine Reaches.mono_pre (by dsimp only [coinsFillUninitDropSpec]; rw [pure_eq_emp ⟨h0, h1', hb⟩, emp_sepConj]; sep_perm)
    (Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (by dsimp only [coinsFillUninitDropSpec]; rw [hp, hc]; exact Entails.rfl)))))
      (hraw rb cap hsp hcap))

private theorem drawWord_trunc8 (tape1 : List (BitVec 8)) (i : Nat) :
    (drawWord tape1 i).truncate 8 = (coinsDraw (tape1.drop (4 * i)) 4).1.getD 0 0#8 := by
  dsimp only [drawWord]; have hd : (coinsDraw (tape1.drop (4 * i)) 4).1.length = 4 := coinsDraw_fst_length _ 4
  rcases hcs : (coinsDraw (tape1.drop (4 * i)) 4).1 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
    <;> try (exfalso; rw [hcs] at hd; simp at hd; done)
  have hle := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp)
  rw [List.drop_zero] at hle; have hhead := congrArg List.head? hle; unfold leBytes32 at hhead
  simp only [List.take_succ_cons, List.head?_cons, Option.some.injEq] at hhead
  simpa using BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hhead)

private theorem ptsToU32_pair_eq (addr : BitVec 64) (w0 w1 : BitVec 32) :
    (ptsToU32 addr .full w0 ∗ ptsToU32 (addr + 4#64) .full w1) =
      ptsTo addr .full (leBytes32 w0 ++ leBytes32 w1) :=
  (ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes32 w0) (bs2 := leBytes32 w1) (by simp [leBytes32])).symm

private theorem join_ptsToU8_8 (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (ptsToU8 p .full b0 ∗ ptsToU8 (p + 1#64) .full b1 ∗ ptsToU8 (p + 2#64) .full b2 ∗ ptsToU8 (p + 3#64) .full b3 ∗
      ptsToU8 (p + 4#64) .full b4 ∗ ptsToU8 (p + 5#64) .full b5 ∗ ptsToU8 (p + 6#64) .full b6 ∗ ptsToU8 (p + 7#64) .full b7) =
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6, b7] := by
  dsimp only [ptsToU8]
  have s7 := (ptsTo_append (addr := p + 6#64) (dq := .full) (bs1 := [b6]) (bs2 := [b7]) (by simp)).symm
  have s6 := (ptsTo_append (addr := p + 5#64) (dq := .full) (bs1 := [b5]) (bs2 := [b6, b7]) (by simp)).symm
  have s5 := (ptsTo_append (addr := p + 4#64) (dq := .full) (bs1 := [b4]) (bs2 := [b5, b6, b7]) (by simp)).symm
  have s4 := (ptsTo_append (addr := p + 3#64) (dq := .full) (bs1 := [b3]) (bs2 := [b4, b5, b6, b7]) (by simp)).symm
  have s3 := (ptsTo_append (addr := p + 2#64) (dq := .full) (bs1 := [b2]) (bs2 := [b3, b4, b5, b6, b7]) (by simp)).symm
  have s2 := (ptsTo_append (addr := p + 1#64) (dq := .full) (bs1 := [b1]) (bs2 := [b2, b3, b4, b5, b6, b7]) (by simp)).symm
  have s1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := [b0]) (bs2 := [b1, b2, b3, b4, b5, b6, b7]) (by simp)).symm
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd,
    List.cons_append, List.nil_append] at s7 s6 s5 s4 s3 s2 s1
  rw [s7, s6, s5, s4, s3, s2, s1]

private theorem join_kem_coins_32 (p : BitVec 64) (tape1 : List (BitVec 8)) :
    (ptsToU8 p .full ((drawWord tape1 0).truncate 8) ∗ ptsToU8 (p + 1#64) .full ((drawWord tape1 1).truncate 8) ∗
      ptsToU8 (p + 2#64) .full ((drawWord tape1 2).truncate 8) ∗ ptsToU8 (p + 3#64) .full ((drawWord tape1 3).truncate 8) ∗
      ptsToU8 (p + 4#64) .full ((drawWord tape1 4).truncate 8) ∗ ptsToU8 (p + 5#64) .full ((drawWord tape1 5).truncate 8) ∗
      ptsToU8 (p + 6#64) .full ((drawWord tape1 6).truncate 8) ∗ ptsToU8 (p + 7#64) .full ((drawWord tape1 7).truncate 8) ∗
      ptsToU8 (p + 8#64) .full ((drawWord tape1 8).truncate 8) ∗ ptsToU8 (p + 9#64) .full ((drawWord tape1 9).truncate 8) ∗
      ptsToU8 (p + 10#64) .full ((drawWord tape1 10).truncate 8) ∗ ptsToU8 (p + 11#64) .full ((drawWord tape1 11).truncate 8) ∗
      ptsToU8 (p + 12#64) .full ((drawWord tape1 12).truncate 8) ∗ ptsToU8 (p + 13#64) .full ((drawWord tape1 13).truncate 8) ∗
      ptsToU8 (p + 14#64) .full ((drawWord tape1 14).truncate 8) ∗ ptsToU8 (p + 15#64) .full ((drawWord tape1 15).truncate 8) ∗
      ptsToU8 (p + 16#64) .full ((drawWord tape1 16).truncate 8) ∗ ptsToU8 (p + 17#64) .full ((drawWord tape1 17).truncate 8) ∗
      ptsToU8 (p + 18#64) .full ((drawWord tape1 18).truncate 8) ∗ ptsToU8 (p + 19#64) .full ((drawWord tape1 19).truncate 8) ∗
      ptsToU8 (p + 20#64) .full ((drawWord tape1 20).truncate 8) ∗ ptsToU8 (p + 21#64) .full ((drawWord tape1 21).truncate 8) ∗
      ptsToU8 (p + 22#64) .full ((drawWord tape1 22).truncate 8) ∗ ptsToU8 (p + 23#64) .full ((drawWord tape1 23).truncate 8) ∗
      ptsToU8 (p + 24#64) .full ((drawWord tape1 24).truncate 8) ∗ ptsToU8 (p + 25#64) .full ((drawWord tape1 25).truncate 8) ∗
      ptsToU8 (p + 26#64) .full ((drawWord tape1 26).truncate 8) ∗ ptsToU8 (p + 27#64) .full ((drawWord tape1 27).truncate 8) ∗
      ptsToU8 (p + 28#64) .full ((drawWord tape1 28).truncate 8) ∗ ptsToU8 (p + 29#64) .full ((drawWord tape1 29).truncate 8) ∗
      ptsToU8 (p + 30#64) .full ((drawWord tape1 30).truncate 8) ∗ ptsToU8 (p + 31#64) .full ((drawWord tape1 31).truncate 8)) ⊢
    ptsTo p .full (initKemCoins tape1) := by
  let b := fun i => (drawWord tape1 i).truncate 8
  have g0 := join_ptsToU8_8 p (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7)
  have g1 := join_ptsToU8_8 (p + 8#64) (b 8) (b 9) (b 10) (b 11) (b 12) (b 13) (b 14) (b 15)
  have g2 := join_ptsToU8_8 (p + 16#64) (b 16) (b 17) (b 18) (b 19) (b 20) (b 21) (b 22) (b 23)
  have g3 := join_ptsToU8_8 (p + 24#64) (b 24) (b 25) (b 26) (b 27) (b 28) (b 29) (b 30) (b 31)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at g1 g2 g3
  let l0 := [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7]; let l1 := [b 8, b 9, b 10, b 11, b 12, b 13, b 14, b 15]
  let l2 := [b 16, b 17, b 18, b 19, b 20, b 21, b 22, b 23]; let l3 := [b 24, b 25, b 26, b 27, b 28, b 29, b 30, b 31]
  have hgroup : (ptsTo p .full l0 ∗ ptsTo (p + 8#64) .full l1 ∗ ptsTo (p + 16#64) .full l2 ∗ ptsTo (p + 24#64) .full l3) =
      ptsTo p .full (initKemCoins tape1) := by
    have a3 := (ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := l2) (bs2 := l3) (by simp [l2, l3])).symm
    have a2 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := l1) (bs2 := l2 ++ l3) (by simp [l1, l2, l3])).symm
    have a1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := l0) (bs2 := l1 ++ (l2 ++ l3)) (by simp [l0, l1, l2, l3])).symm
    simp only [l0, l1, l2, l3, List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd,
      List.cons_append, List.nil_append] at a3 a2 a1 ⊢
    rw [a3, a2, a1]; congr 1
    have hr : List.range 32 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by decide
    unfold initKemCoins; rw [hr]; simp only [b, drawWord_trunc8]; rfl
  dsimp only [b, l0, l1, l2, l3] at g0 g1 g2 g3 hgroup
  rw [← hgroup, ← g0, ← g1, ← g2, ← g3]; sep_perm

private theorem params758_kpk_lens (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
      (ptsToU64 (spF + 0x418#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x420#64) .full 1568#64 ∗
        ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw) ∗
      ((ptsToU64 (spF + 0x418#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x420#64) .full 1568#64 ∗
        ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw) -∗
        Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  dsimp only [Bug02Params758]; refine pure_sepConj_elim_left fun hp => ?_
  rw [pure_eq_emp hp]; simp only [emp_sepConj]; refine mk_lens (by sep_frame; exact Entails.rfl) ?_; sep_perm

private theorem params758_spk3f8_selfS_lens (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU8 (spF + 0x449#64) .full (if selfS then 1#8 else 0#8)) ∗
      ((PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU8 (spF + 0x449#64) .full (if selfS then 1#8 else 0#8)) -∗
        Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  unfold Bug02Params758; refine pure_sepConj_elim_left fun hp => ?_
  rw [pure_eq_emp hp]; simp only [emp_sepConj]; refine mk_lens (by sep_frame; exact Entails.rfl) ?_; sep_perm

private def kemCtSerializeBorrowSpec (m : MallocngIface onExit pl) (selfPtr bufPtr : BitVec 64)
    (ct : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ ct.length = 1568 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + 1568 ≤ 2 ^ 64 ∧
      mallocPhysCost 1569 ≤ physAvail ∧ mallocSlotsCost 1569 ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full bufPtr ∗ ptsToU64 (selfPtr + 8#64) .full 1568#64 ∗
    ptsTo bufPtr .full ct ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ptsToU64 selfPtr .full bufPtr ∗ ptsToU64 (selfPtr + 8#64) .full 1568#64 ∗ ptsTo bufPtr .full ct ∗
    BoxSliceRegsOwn m.Block rb'.x0 rb'.x1 (8#8 :: ct) ∗
    m.Heap (physAvail - mallocPhysCost 1569) (slotsAvail - mallocSlotsCost 1569)

private #derive_abi_frames kemCtSerializeBorrowSpec

private theorem bug02_kem_ct_serialize_borrowed_ok
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (selfPtr bufPtr : BitVec 64) {ct : List (BitVec 8)} (hlen : ct.length = 1568) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr kemCiphertextSerializeSym) ctx
      (kemCtSerializeBorrowSpec m selfPtr bufPtr ct pa sa) := by
  let qh : Qp := Qp.full.div2
  have hnot_full : ¬ (Dfrac.own qh = Dfrac.full) := fun h => by
    have hv := congrArg (fun d => match d with | .own q => q.val | .discarded => 0) h
    dsimp only [qh, Dfrac.full, Qp.div2, Qp.full] at hv; grind
  let Rhalf : SepProp :=
    ptsTo selfPtr (.own qh) (leBytes64 bufPtr) ∗
    ptsTo (selfPtr + 8#64) (.own qh) (leBytes64 1568#64) ∗
    ptsTo bufPtr (.own qh) ct
  refine AbiCallOk.conseq
    (spec := (kemCiphertextSerializeSpec m selfPtr (.own qh) ct pa sa).frame Rhalf)
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
    (AbiCallOk.frame Rhalf (env.kem_ct_serialize_ok selfPtr (.own qh) ct pa sa))
  · dsimp only [kemCtSerializeBorrowSpec, AbiSpec.frame, kemCiphertextSerializeSpec, Rhalf, ptsToU64]
    refine pure_sepConj_elim_left fun ⟨hx0, _, hs16, hne, hbnd, hpa, hsa⟩ => ?_
    rw [ptsTo_halve selfPtr Qp.full (leBytes64 bufPtr),
      ptsTo_halve (selfPtr + 8#64) Qp.full (leBytes64 1568#64), ptsTo_halve bufPtr Qp.full ct]
    have hbox : (ptsTo selfPtr (.own qh) (leBytes64 bufPtr) ∗
        ptsTo (selfPtr + 8#64) (.own qh) (leBytes64 1568#64) ∗ ptsTo bufPtr (.own qh) ct) ⊢
        RustBoxSliceOwn m.Block selfPtr (.own qh) ct := by
      dsimp only [RustBoxSliceOwn, ptsToU64]; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      rw [pure_eq_emp ⟨hs16, by omega, hne, by omega⟩, emp_sepConj]
      simp only [hlen, show (1568 = 0) = False by decide, eq_false hnot_full, ↓reduceIte, sepConj_emp]; sep_perm
    rw [pure_eq_emp ⟨hx0, hlen, hpa, hsa⟩, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ hbox)); sep_perm
  · dsimp only [kemCtSerializeBorrowSpec, AbiSpec.frame, kemCiphertextSerializeSpec, RustBoxSliceOwn, Rhalf, ptsToU64]
    rw [sepExists_sepConj_left, sepExists_sepConj_left]; refine sepExists_elim fun b' => ?_
    simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    simp only [hlen, show (1568 = 0) = False by decide, eq_false hnot_full, ↓reduceIte, sepConj_emp]
    refine Entails.trans (by sep_frame; exact Entails.rfl :
      _ ⊢ (ptsTo selfPtr (.own qh) (leBytes64 b') ∗ ptsTo selfPtr (.own qh) (leBytes64 bufPtr)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (AtomSep.extract_pers (ptsTo_agree rfl))) ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hle_eq => ?_
    have hb_eq : b' = bufPtr := by simpa using congrArg (fun bs => word64OfBytesLE bs 0) hle_eq
    subst hb_eq
    rw [ptsTo_halve selfPtr Qp.full (leBytes64 b'),
      ptsTo_halve (selfPtr + 8#64) Qp.full (leBytes64 1568#64), ptsTo_halve b' Qp.full ct]; sep_perm

private theorem reaches_forget_ptsTo_at {pc : BitVec 64} {P R : SepProp} (p : BitVec 64) (n : Nat)
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo p .full bs ∗ R) (hlen : bs.length = n)
    (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) : Reaches onExit pc P post :=
  reaches_forget_ptsTo_len (bs := bs) p n hlen hperm hk

private theorem reaches_forget_u32 {pc : BitVec 64} {P R : SepProp} (p : BitVec 64) (v : BitVec 32)
    {post : BitVec 64 → SepProp} (hperm : P ⊢ ptsToU32 p .full v ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 4 ∗ R) post) : Reaches onExit pc P post :=
  reaches_forget_ptsTo_len (bs := leBytes32 v) p 4 rfl hperm hk

private theorem split32_8_16_8 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsToU128 (p + 8#64) .full (word128OfBytesLE (bs.drop 8) 0) ∗
       ptsToU64 (p + 24#64) .full (word64OfBytesLE (bs.drop 24) 0)) := by
  rw [split_ptsTo_word64 p (n := 24) hl, split_ptsTo_word128 (p + 8#64) (n := 8) (by simp [hl]),
    split_ptsTo_word64 ((p + 8#64) + 16#64) (n := 0) (by simp [hl]),
    List.eq_nil_of_length_eq_zero (by simp [hl] : (((bs.drop 8).drop 16).drop 8).length = 0),
    AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

private theorem split32_16_16 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128 p (n := 16) hl, split_ptsTo_word128 (p + 16#64) (n := 0) (by simp [hl]),
    List.eq_nil_of_length_eq_zero (by simp [hl] : ((bs.drop 16).drop 16).length = 0),
    AtomSep.ptsTo_nil, sepConj_emp]

private theorem pack64_lo32 (a b : BitVec 32) :
    (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)).truncate 32 = a := by
  ext i hi; simp [BitVec.truncate_eq_setWidth]

private theorem pack64_hi32 (a b : BitVec 32) :
    ((a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) >>> 32).truncate 32 = b := by
  ext i hi; simp [BitVec.truncate_eq_setWidth, show 32 + i < 64 by omega]
  simp [BitVec.getLsbD, BitVec.getElem_eq_testBit_toNat]

private theorem leBytes64_pack32 (a b : BitVec 32) :
    leBytes64 (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) = leBytes32 a ++ leBytes32 b := by
  have hb : ∀ (k : Nat), k < 4 →
      ((a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) >>> (8 * k)).truncate 8 =
        (a >>> (8 * k)).truncate 8 := fun k hk => by
    ext i hi
    simp [BitVec.truncate_eq_setWidth, show 8 * k + i < 64 by omega, show 8 * k + i < 32 by omega]
  have hc : ∀ (k : Nat), k < 4 →
      ((a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) >>> (32 + 8 * k)).truncate 8 =
        (b >>> (8 * k)).truncate 8 := fun k hk => by
    ext i hi
    have ha0 : a.getLsbD (32 + 8 * k + i) = false := by
      have hlt : a.toNat < 2 ^ (32 + 8 * k + i) :=
        Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega))
      simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    simp [BitVec.truncate_eq_setWidth, show 32 + 8 * k + i < 64 by omega,
      show ¬(32 + 8 * k + i < 32) by omega, ha0, show 32 + 8 * k + i - 32 = 8 * k + i by omega]
  unfold leBytes64 leBytes32
  have h0 := hb 0 (by decide); have h1 := hb 1 (by decide); have h2 := hb 2 (by decide); have h3 := hb 3 (by decide)
  have h4 := hc 0 (by decide); have h5 := hc 1 (by decide); have h6 := hc 2 (by decide); have h7 := hc 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, BitVec.ushiftRight_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  exact congrArg₂ List.cons h0 (congrArg₂ List.cons h1 (congrArg₂ List.cons h2 (congrArg₂ List.cons h3
    (congrArg₂ List.cons h4 (congrArg₂ List.cons h5 (congrArg₂ List.cons h6 (congrArg₂ List.cons h7 rfl)))))))

private theorem split_createChain_ok (sret dstRk dstCk : BitVec 64) {sendRk : List (BitVec 8)}
    (sendCk : ChainKey) (hrk32 : sendRk.length = 32) (hdstCk : dstCk.toNat + 36 ≤ 2 ^ 64) :
    ∃ (w0 w28 ck0 : BitVec 32) (x20 : BitVec 64) (q4 ck4 qTail : BitVec 128),
      ((ptsTo (sret + 4#64) .full sendRk ∗ ChainKeyAt (sret + 0x24#64) .full sendCk) ⊢
        ptsToU32 (sret + 4#64) .full w0 ∗ ptsToU128 (sret + 8#64) .full q4 ∗ ptsToU64 (sret + 0x18#64) .full x20 ∗
        ptsToU64 (sret + 0x20#64) .full (w28.zeroExtend 64 ||| (ck0.zeroExtend 64 <<< 32)) ∗
        ptsToU128 (sret + 0x28#64) .full ck4 ∗ ptsToU128 (sret + 0x38#64) .full qTail) ∧
      ((ptsTo dstRk .full (leBytes32 w0) ∗ ptsTo (dstRk + 4#64) .full (leBytes128 q4) ∗
          ptsTo (dstRk + 0x14#64) .full (leBytes64 x20) ∗ ptsTo (dstRk + 0x1c#64) .full (leBytes32 w28)) ⊢
        ptsTo dstRk .full sendRk) ∧
      ((ptsTo dstCk .full (leBytes32 ck0) ∗ ptsTo (dstCk + 4#64) .full (leBytes128 ck4) ∗
          ptsTo (dstCk + 0x14#64) .full (leBytes128 qTail)) ⊢ ChainKeyAt dstCk .full sendCk) := by
  let ckBs := keyToBytes32 sendCk.key; have hck32 : ckBs.length = 32 := by simp [ckBs, keyToBytes32]
  let w0 := word32OfBytesLE sendRk 0; let q4 := word128OfBytesLE (sendRk.drop 4) 0
  let x20 := word64OfBytesLE (sendRk.drop 20) 0; let w28 := word32OfBytesLE (sendRk.drop 28) 0
  let ck0 := word32OfBytesLE ckBs 0; let ck4 := word128OfBytesLE (ckBs.drop 4) 0
  let qTail := word128OfBytesLE (ckBs.drop 20 ++ leBytes32 sendCk.index) 0
  have ew0 : leBytes32 w0 = sendRk.take 4 := by
    simpa only [List.drop_zero] using AtomSep.Pure.leBytes32_word32OfBytesLE (xs := sendRk) (off := 0) (by omega)
  have eq4 : leBytes128 q4 = (sendRk.drop 4).take 16 := by
    simpa only [List.drop_zero] using AtomSep.Pure.leBytes128_word128OfBytesLE (xs := sendRk.drop 4) (off := 0) (by simp [hrk32])
  have ex20 : leBytes64 x20 = (sendRk.drop 20).take 8 := by
    simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := sendRk.drop 20) (off := 0) (by simp [hrk32])
  have ew28 : leBytes32 w28 = sendRk.drop 28 := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := sendRk.drop 28) (off := 0) (by simp [hrk32]),
      List.drop_zero, List.take_of_length_le (by simp [hrk32])]
  have hrk_eq : leBytes32 w0 ++ (leBytes128 q4 ++ (leBytes64 x20 ++ leBytes32 w28)) = sendRk := by
    rw [ew0, eq4, ex20, ew28,
      show (sendRk.drop 20).take 8 ++ sendRk.drop 28 = sendRk.drop 20 by
        simpa [List.drop_drop] using List.take_append_drop 8 (sendRk.drop 20),
      show (sendRk.drop 4).take 16 ++ sendRk.drop 20 = sendRk.drop 4 by
        simpa [List.drop_drop] using List.take_append_drop 16 (sendRk.drop 4), List.take_append_drop]
  have eck0 : leBytes32 ck0 = ckBs.take 4 := by
    simpa only [List.drop_zero] using AtomSep.Pure.leBytes32_word32OfBytesLE (xs := ckBs) (off := 0) (by omega)
  have eck4 : leBytes128 ck4 = (ckBs.drop 4).take 16 := by
    simpa only [List.drop_zero] using AtomSep.Pure.leBytes128_word128OfBytesLE (xs := ckBs.drop 4) (off := 0) (by simp [hck32])
  have eqTail : leBytes128 qTail = ckBs.drop 20 ++ leBytes32 sendCk.index := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := ckBs.drop 20 ++ leBytes32 sendCk.index) (off := 0) (by simp [hck32]),
      List.drop_zero, List.take_of_length_le (by simp [hck32])]
  have hck_eq : leBytes32 ck0 ++ (leBytes128 ck4 ++ ckBs.drop 20) = ckBs := by
    rw [eck0, eck4,
      show (ckBs.drop 4).take 16 ++ ckBs.drop 20 = ckBs.drop 4 by
        simpa [List.drop_drop] using List.take_append_drop 16 (ckBs.drop 4), List.take_append_drop]
  have hrk_pts : ∀ p : BitVec 64, ptsTo p .full sendRk =
      (ptsTo p .full (leBytes32 w0) ∗ ptsTo (p + 4#64) .full (leBytes128 q4) ∗
       ptsTo (p + 0x14#64) .full (leBytes64 x20) ∗ ptsTo (p + 0x1c#64) .full (leBytes32 w28)) := fun p => by
    conv_lhs => rw [← hrk_eq]
    rw [ptsTo_append (addr := p) (bs1 := leBytes32 w0) (by simp), show BitVec.ofNat 64 (leBytes32 w0).length = 4#64 from rfl,
      ptsTo_append (addr := p + 4#64) (bs1 := leBytes128 q4) (by simp), show BitVec.ofNat 64 (leBytes128 q4).length = 16#64 from rfl,
      ptsTo_append (addr := (p + 4#64) + 16#64) (bs1 := leBytes64 x20) (by simp), show BitVec.ofNat 64 (leBytes64 x20).length = 8#64 from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hck_pts : ∀ p : BitVec 64, (ptsTo p .full ckBs ∗ ptsToU32 (p + 0x20#64) .full sendCk.index) =
      (ptsTo p .full (leBytes32 ck0) ∗ ptsTo (p + 4#64) .full (leBytes128 ck4) ∗
       ptsTo (p + 0x14#64) .full (leBytes128 qTail)) := fun p => by
    dsimp only [ptsToU32]; conv_lhs => rw [← hck_eq]
    rw [ptsTo_append (addr := p) (bs1 := leBytes32 ck0) (by simp [hck32]), show BitVec.ofNat 64 (leBytes32 ck0).length = 4#64 from rfl,
      ptsTo_append (addr := p + 4#64) (bs1 := leBytes128 ck4) (by simp [hck32]), show BitVec.ofNat 64 (leBytes128 ck4).length = 16#64 from rfl,
      eqTail, ptsTo_append (addr := p + 0x14#64) (bs1 := ckBs.drop 20) (bs2 := leBytes32 sendCk.index) (by simp [hck32]),
      show BitVec.ofNat 64 (ckBs.drop 20).length = 12#64 by simp [hck32]]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  refine ⟨w0, w28, ck0, x20, q4, ck4, qTail, ?_,
    by rw [hrk_pts dstRk]; sep_perm,
    by dsimp only [ChainKeyAt]; rw [pure_eq_emp hdstCk, emp_sepConj, hck_pts dstCk]; sep_perm⟩
  dsimp only [ChainKeyAt]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(sret + 0x24#64).toNat + 36 ≤ 2 ^ 64⌝ ∗
    (ptsTo (sret + 4#64) .full sendRk ∗ (ptsTo (sret + 0x24#64) .full ckBs ∗
      ptsToU32 ((sret + 0x24#64) + 0x20#64) .full sendCk.index))) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  rw [hrk_pts (sret + 4#64), hck_pts (sret + 0x24#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hstrad : (ptsTo (sret + 0x20#64) .full (leBytes32 w28) ∗ ptsTo (sret + 0x24#64) .full (leBytes32 ck0)) =
      ptsTo (sret + 0x20#64) .full (leBytes64 (w28.zeroExtend 64 ||| (ck0.zeroExtend 64 <<< 32))) := by
    rw [leBytes64_pack32, ptsTo_append (addr := sret + 0x20#64) (bs1 := leBytes32 w28) (bs2 := leBytes32 ck0) (by simp),
      show BitVec.ofNat 64 (leBytes32 w28).length = 4#64 from rfl,
      show (sret + 0x20#64) + 4#64 = sret + 0x24#64 by bv_omega]
  dsimp only [ptsToU32, ptsToU64, ptsToU128]
  refine Entails.trans (by sep_frame; exact Entails.rfl :
    _ ⊢ (ptsTo (sret + 0x20#64) .full (leBytes32 w28) ∗ ptsTo (sret + 0x24#64) .full (leBytes32 ck0)) ∗ _) ?_
  rw [hstrad]; sep_perm

private theorem fold_spqrParamsOwn (p authPtr : BitVec 64) {pqrKey pad4 : List (BitVec 8)} (selfS : Bool)
    (hp : p.toNat + 0x28 ≤ 2 ^ 64) (hpad : pad4.length = 4) (hauth_ne : authPtr ≠ 0#64)
    (hpqr32 : pqrKey.length = 32) (hauth_bnd : authPtr.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 authPtr) ∗ ptsTo (p + 8#64) .full (leBytes64 32#64) ∗
      ptsTo (p + 0x10#64) .full (leBytes32 (if selfS then 0xffffffff#32 else 25000#32)) ∗
      ptsTo (p + 0x14#64) .full (leBytes32 2000#32) ∗
      ptsTo (p + 0x18#64) .full (leBytes64 0x0000000100000000#64) ∗
      ptsTo (p + 0x20#64) .full (leBytes32 1#32) ∗ ptsTo (p + 0x24#64) .full pad4 ∗
      ptsTo authPtr .full pqrKey) ⊢
      SpqrParamsOwn p authPtr .full .full (initSpqrParams pqrKey selfS) := by
  have hd0 : ptsTo (p + 0x18#64) .full (leBytes64 0x0000000100000000#64) =
      (ptsToU32 (p + 0x18#64) .full 0#32 ∗ ptsToU32 (p + 0x1c#64) .full 1#32) := by
    dsimp only [ptsToU32]
    have ha := ptsTo_append (addr := p + 0x18#64) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes32 1#32) (by decide)
    rw [show leBytes32 0#32 ++ leBytes32 1#32 = leBytes64 0x0000000100000000#64 from rfl,
      show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl,
      show (p + 0x18#64) + 4#64 = p + 0x1c#64 by bv_omega] at ha; exact ha
  rw [hd0]; unfold SpqrParamsOwn; refine Entails.trans ?_ (sepExists_intro _ pad4); dsimp only [initSpqrParams]
  rw [pure_eq_emp ⟨hp, hpad, hauth_ne, by omega, by omega⟩, emp_sepConj,
    show BitVec.ofNat 64 pqrKey.length = 32#64 by simp [hpqr32]]
  dsimp only [ptsToU64, ptsToU32, CryptoVerification.LibsignalSpqrV1.Direction.toI32,
    CryptoVerification.LibsignalSpqrV1.Version.toI32]; sep_perm

private theorem reaches_forget_spqrParams {pc p authPtr : BitVec 64} {P R : SepProp} {pqrKey : List (BitVec 8)}
    (selfS : Bool) (hpqr32 : pqrKey.length = 32) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ SpqrParamsOwn p authPtr .full .full (initSpqrParams pqrKey selfS) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 0x28 ∗ ptsToUninit authPtr 32 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [SpqrParamsOwn]; rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun pad => ?_; simp only [sepConj_assoc]
  refine Reaches.pure_left fun ⟨_, hl4, _, _, _⟩ => ?_
  refine reaches_forget_u64 p _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 (p + 8#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u32 (p + 0x10#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u32 (p + 0x14#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_u32 (p + 0x18#64) _ (by sep_frame; exact Entails.rfl)
            (reaches_forget_u32 (p + 0x1c#64) _ (by sep_frame; exact Entails.rfl)
              (reaches_forget_u32 (p + 0x20#64) _ (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_at (p + 0x24#64) 4 (by sep_frame; exact Entails.rfl) hl4
                  (reaches_forget_ptsTo_at authPtr 32 (by dsimp only [initSpqrParams]; sep_frame; exact Entails.rfl) hpqr32 ?_))))))))
  have hm := uninit_seg p [8, 8, 4, 4, 4, 4, 4, 4] (N := 0x28)
  exact Reaches.mono_pre (by rw [hm]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

/-! ## 2. 32 `coins_fill(4)` Draws & `initKemCoins` Packing (`+0x0b84..+0x0fa8`) -/

private def CoinsFrameEq (r0 r : MachineRegs) : Prop :=
  r.x19 = r0.x19 ∧ r.x20 = r0.x20 ∧ r.x21 = r0.x21 ∧ r.x29 = r0.x29

private theorem coinsFrameEq_trans {a b c : MachineRegs} (h1 : CoinsFrameEq a b) (h2 : CoinsFrameEq b c) :
    CoinsFrameEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

local macro "bug02_coins4_quad" ctx:ident "," env:ident "," dqTape:ident "," rb0:ident "," np1:ident "," tape1:ident "," hsimd:ident ","
    o0:num "," k0:num "," o1:num "," k1:num "," o2:num "," k2:num "," o3:num "," k3:num : tactic =>
  `(tactic| (
    have v0 := ($env).hpl.no_veneers bug02InitiateAtom.id $o0; sym_steps to $o0
    (apply reaches_clean_ctx $ctx; (case h => infer_instance))
    sym_call (bug02_coins4_step_ok $env $dqTape ((MachineRegs.sp $rb0 - 7392#64) + 0x15f0#64) $np1 $tape1 $k0)
    have cs := ‹CalleeSavedPreserved _ _›; replace $hsimd := simdCsEq_of_cs $hsimd cs; clear cs v0
    have v1 := ($env).hpl.no_veneers bug02InitiateAtom.id $o1; sym_steps to $o1
    (apply reaches_clean_ctx $ctx; (case h => infer_instance))
    sym_call (bug02_coins4_step_ok $env $dqTape ((MachineRegs.sp $rb0 - 7392#64) + 0x15f0#64) $np1 $tape1 $k1)
    have cs := ‹CalleeSavedPreserved _ _›; replace $hsimd := simdCsEq_of_cs $hsimd cs; clear cs v1
    have v2 := ($env).hpl.no_veneers bug02InitiateAtom.id $o2; sym_steps to $o2
    (apply reaches_clean_ctx $ctx; (case h => infer_instance))
    sym_call (bug02_coins4_step_ok $env $dqTape ((MachineRegs.sp $rb0 - 7392#64) + 0x15f0#64) $np1 $tape1 $k2)
    have cs := ‹CalleeSavedPreserved _ _›; replace $hsimd := simdCsEq_of_cs $hsimd cs; clear cs v2
    have v3 := ($env).hpl.no_veneers bug02InitiateAtom.id $o3; sym_steps to $o3
    (apply reaches_clean_ctx $ctx; (case h => infer_instance))
    sym_call (bug02_coins4_step_ok $env $dqTape ((MachineRegs.sp $rb0 - 7392#64) + 0x15f0#64) $np1 $tape1 $k3)
    have cs := ‹CalleeSavedPreserved _ _›; replace $hsimd := simdCsEq_of_cs $hsimd cs; clear cs v3))

set_option maxHeartbeats 400000 in
private theorem bug02_coins_0_to_3 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp}
    {post : BitVec 64 → SepProp} (np1 : BitVec 64) (tape1 : List (BitVec 8))
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7392 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7392#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r4 : MachineRegs, let spF := rb0.sp - 7392#64
      r4.sp = spF → CoinsFrameEq rb r4 → SimdCsEq rb0 r4 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xbec#64)
        (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x68#64) .full (drawWord tape1 0) ∗
          ptsToU32 (spF + 0x60#64) .full (drawWord tape1 1) ∗ ptsToU32 (spF + 0x5c#64) .full (drawWord tape1 2) ∗
          ptsToU32 (spF + 0x15f0#64) .full (drawWord tape1 3) ∗
          CoinsState pl dqTape (npAfter np1 tape1 4) (tape1.drop (4 * 4)) ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xb84#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x68#64) 4 ∗ ptsToUninit (spF + 0x5c#64) 8 ∗
        ptsToUninit (spF + 0x15f0#64) 4 ∗ CoinsState pl dqTape np1 tape1 ∗ Keep) post := by
  have hcode := env.hcode; have _ := hcode
  have h15f0_4 : ((rb0.sp - 7392#64) + 0x15f0#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have _ := h15f0_4; intro spF
  have h5c_sp : ptsToUninit (spF + 0x5c#64) 8 = (ptsToUninit (spF + 0x5c#64) 4 ∗ ptsToUninit (spF + 0x60#64) 4) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg (spF + 0x5c#64) [4, 4]
  sep_rw [Entails.of_eq h5c_sp]
  have hc0 : CoinsState pl dqTape np1 tape1 = CoinsState pl dqTape (npAfter np1 tape1 0) (tape1.drop (4 * 0)) := by
    dsimp only [npAfter]; simp
  rw [hc0, regs_eq_of_fields rb { rb with sp := spF } (hsp := hsp)]; dsimp only [spF]; clear hc0 h5c_sp
  bug02_coins4_quad ctx, env, dqTape, rb0, np1, tape1, hsimd, 0xb94, 0, 0xbb0, 1, 0xbcc, 2, 0xbe8, 3
  sym_bind_regs rOut; exact Reaches.mono_pre (by sep_perm) (hk rOut rfl ⟨rfl, rfl, rfl, rfl⟩ hsimd)

local macro "bug02_prove_coins_mid" ctx:ident "," env:ident "," dqTape:ident "," rb0:ident "," rb:ident "," np1:ident "," tape1:ident ","
    hsp:ident "," hsimd:ident "," hk:ident "," slotOff:term "," o0:num "," k0:num "," o1:num "," k1:num "," o2:num "," k2:num "," o3:num "," k3:num : tactic =>
  `(tactic| (
    have hcode := ($env).hcode; have _ := hcode
    have h15f0_4 : ((MachineRegs.sp $rb0 - 7392#64) + 0x15f0#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
    have _ := h15f0_4; intro spF
    have hsp16 : ptsToUninit (spF + $slotOff) 16 =
        (ptsToUninit (spF + $slotOff) 4 ∗ ptsToUninit (spF + ($slotOff + 4#64)) 4 ∗
          ptsToUninit (spF + ($slotOff + 8#64)) 4 ∗ ptsToUninit (spF + ($slotOff + 12#64)) 4) := by
      simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg (spF + $slotOff) [4, 4, 4, 4]
    sep_rw [Entails.of_eq hsp16]; rw [regs_eq_of_fields $rb { $rb with sp := spF } (hsp := $hsp)]; dsimp only [spF]; clear hsp16
    bug02_coins4_quad $ctx, $env, $dqTape, $rb0, $np1, $tape1, $hsimd, $o0, $k0, $o1, $k1, $o2, $k2, $o3, $k3
    sym_bind_regs rOut; exact Reaches.mono_pre (by sep_perm) ($hk rOut rfl ⟨rfl, rfl, rfl, rfl⟩ $hsimd)))

set_option maxHeartbeats 400000 in
private theorem bug02_coins_4_to_7 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp}
    {post : BitVec 64 → SepProp} (np1 : BitVec 64) (tape1 : List (BitVec 8))
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7392 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7392#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r8 : MachineRegs, let spF := rb0.sp - 7392#64; r8.sp = spF → CoinsFrameEq rb r8 → SimdCsEq rb0 r8 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xc5c#64)
        (ctx ∗ regsOwn r8 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x58#64) .full (drawWord tape1 3) ∗
          ptsToU32 (spF + 0x54#64) .full (drawWord tape1 4) ∗ ptsToU32 (spF + 0x50#64) .full (drawWord tape1 5) ∗
          ptsToU32 (spF + 0x4c#64) .full (drawWord tape1 6) ∗ ptsToU32 (spF + 0x15f0#64) .full (drawWord tape1 7) ∗
          CoinsState pl dqTape (npAfter np1 tape1 8) (tape1.drop (4 * 8)) ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xbec#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x4c#64) 16 ∗
        ptsToU32 (spF + 0x15f0#64) .full (drawWord tape1 3) ∗
        CoinsState pl dqTape (npAfter np1 tape1 4) (tape1.drop (4 * 4)) ∗ Keep) post := by
  bug02_prove_coins_mid ctx, env, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x4c#64, 0xc04, 4, 0xc20, 5, 0xc3c, 6, 0xc58, 7

set_option maxHeartbeats 400000 in
private theorem bug02_coins_8_to_11 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp}
    {post : BitVec 64 → SepProp} (np1 : BitVec 64) (tape1 : List (BitVec 8))
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7392 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7392#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r12 : MachineRegs, let spF := rb0.sp - 7392#64; r12.sp = spF → CoinsFrameEq rb r12 → SimdCsEq rb0 r12 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xccc#64)
        (ctx ∗ regsOwn r12 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x48#64) .full (drawWord tape1 7) ∗
          ptsToU32 (spF + 0x44#64) .full (drawWord tape1 8) ∗ ptsToU32 (spF + 0x40#64) .full (drawWord tape1 9) ∗
          ptsToU32 (spF + 0x3c#64) .full (drawWord tape1 10) ∗ ptsToU32 (spF + 0x15f0#64) .full (drawWord tape1 11) ∗
          CoinsState pl dqTape (npAfter np1 tape1 12) (tape1.drop (4 * 12)) ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xc5c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x3c#64) 16 ∗
        ptsToU32 (spF + 0x15f0#64) .full (drawWord tape1 7) ∗
        CoinsState pl dqTape (npAfter np1 tape1 8) (tape1.drop (4 * 8)) ∗ Keep) post := by
  bug02_prove_coins_mid ctx, env, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x3c#64, 0xc74, 8, 0xc90, 9, 0xcac, 10, 0xcc8, 11

set_option maxHeartbeats 400000 in
private theorem bug02_coins_12_to_15 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp}
    {post : BitVec 64 → SepProp} (np1 : BitVec 64) (tape1 : List (BitVec 8))
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7392 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7392#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r16 : MachineRegs, let spF := rb0.sp - 7392#64; r16.sp = spF → CoinsFrameEq rb r16 → SimdCsEq rb0 r16 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xd3c#64)
        (ctx ∗ regsOwn r16 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x38#64) .full (drawWord tape1 11) ∗
          ptsToU32 (spF + 0x34#64) .full (drawWord tape1 12) ∗ ptsToU32 (spF + 0x30#64) .full (drawWord tape1 13) ∗
          ptsToU32 (spF + 0x2c#64) .full (drawWord tape1 14) ∗ ptsToU32 (spF + 0x15f0#64) .full (drawWord tape1 15) ∗
          CoinsState pl dqTape (npAfter np1 tape1 16) (tape1.drop (4 * 16)) ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xccc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x2c#64) 16 ∗
        ptsToU32 (spF + 0x15f0#64) .full (drawWord tape1 11) ∗
        CoinsState pl dqTape (npAfter np1 tape1 12) (tape1.drop (4 * 12)) ∗ Keep) post := by
  bug02_prove_coins_mid ctx, env, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x2c#64, 0xce4, 12, 0xd00, 13, 0xd1c, 14, 0xd38, 15

set_option maxHeartbeats 400000 in
private theorem bug02_coins_16_to_19 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp}
    {post : BitVec 64 → SepProp} (np1 : BitVec 64) (tape1 : List (BitVec 8))
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7392 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7392#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r20 : MachineRegs, let spF := rb0.sp - 7392#64; r20.sp = spF → CoinsFrameEq rb r20 → SimdCsEq rb0 r20 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xdac#64)
        (ctx ∗ regsOwn r20 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x28#64) .full (drawWord tape1 15) ∗
          ptsToU32 (spF + 0x24#64) .full (drawWord tape1 16) ∗ ptsToU32 (spF + 0x20#64) .full (drawWord tape1 17) ∗
          ptsToU32 (spF + 0x1c#64) .full (drawWord tape1 18) ∗ ptsToU32 (spF + 0x15f0#64) .full (drawWord tape1 19) ∗
          CoinsState pl dqTape (npAfter np1 tape1 20) (tape1.drop (4 * 20)) ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xd3c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x1c#64) 16 ∗
        ptsToU32 (spF + 0x15f0#64) .full (drawWord tape1 15) ∗
        CoinsState pl dqTape (npAfter np1 tape1 16) (tape1.drop (4 * 16)) ∗ Keep) post := by
  bug02_prove_coins_mid ctx, env, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x1c#64, 0xd54, 16, 0xd70, 17, 0xd8c, 18, 0xda8, 19

set_option maxHeartbeats 400000 in
private theorem bug02_coins_20_to_23 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp}
    {post : BitVec 64 → SepProp} (np1 : BitVec 64) (tape1 : List (BitVec 8))
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7392 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7392#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r24 : MachineRegs, let spF := rb0.sp - 7392#64; r24.sp = spF → CoinsFrameEq rb r24 → SimdCsEq rb0 r24 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xe1c#64)
        (ctx ∗ regsOwn r24 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x18#64) .full (drawWord tape1 19) ∗
          ptsToU32 (spF + 0x14#64) .full (drawWord tape1 20) ∗ ptsToU32 (spF + 0x10#64) .full (drawWord tape1 21) ∗
          ptsToU32 (spF + 0x0c#64) .full (drawWord tape1 22) ∗ ptsToU32 (spF + 0x15f0#64) .full (drawWord tape1 23) ∗
          CoinsState pl dqTape (npAfter np1 tape1 24) (tape1.drop (4 * 24)) ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xdac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x0c#64) 16 ∗
        ptsToU32 (spF + 0x15f0#64) .full (drawWord tape1 19) ∗
        CoinsState pl dqTape (npAfter np1 tape1 20) (tape1.drop (4 * 20)) ∗ Keep) post := by
  bug02_prove_coins_mid ctx, env, dqTape, rb0, rb, np1, tape1, hsp, hsimd, hk, 0x0c#64, 0xdc4, 20, 0xde0, 21, 0xdfc, 22, 0xe18, 23

set_option maxHeartbeats 400000 in
private theorem bug02_coins_24_to_27 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp}
    {post : BitVec 64 → SepProp} (sretPtr np1 : BitVec 64) (tape1 : List (BitVec 8))
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7392 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7392#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 7392#64) + 0x338#64) (hx21 : rb.x21 = (rb0.sp - 7392#64) + 0x378#64)
    (hx29 : rb.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r28 : MachineRegs, let spF := rb0.sp - 7392#64
      r28.sp = spF → r28.x19 = sretPtr → r28.x20 = spF + 0x338#64 → r28.x21 = spF + 0x378#64 →
      r28.x22 = (drawWord tape1 25).zeroExtend 64 → r28.x25 = (drawWord tape1 24).zeroExtend 64 →
      r28.x26 = (drawWord tape1 26).zeroExtend 64 → r28.x29 = spF + 0x1c80#64 → SimdCsEq rb0 r28 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xe80#64)
        (ctx ∗ regsOwn r28 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x08#64) .full (drawWord tape1 23) ∗
          ptsToU32 (spF + 0x15f0#64) .full (drawWord tape1 27) ∗
          CoinsState pl dqTape (npAfter np1 tape1 28) (tape1.drop (4 * 28)) ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xe1c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 4 ∗
        ptsToU32 (spF + 0x15f0#64) .full (drawWord tape1 23) ∗
        CoinsState pl dqTape (npAfter np1 tape1 24) (tape1.drop (4 * 24)) ∗ Keep) post := by
  have hcode := env.hcode; have _ := hcode
  have h15f0_4 : ((rb0.sp - 7392#64) + 0x15f0#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have _ := h15f0_4; intro spF
  rw [regs_eq_of_fields rb { rb with
      sp := spF, x19 := sretPtr, x20 := spF + 0x338#64, x21 := spF + 0x378#64, x29 := spF + 0x1c80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]
  bug02_coins4_quad ctx, env, dqTape, rb0, np1, tape1, hsimd, 0xe34, 24, 0xe4c, 25, 0xe64, 26, 0xe7c, 27
  sym_bind_regs rOut; exact Reaches.mono_pre (by sep_perm) (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl hsimd)

set_option maxHeartbeats 400000 in
private theorem bug02_coins_28_to_31 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp}
    {post : BitVec 64 → SepProp} (sretPtr np1 : BitVec 64) (tape1 : List (BitVec 8))
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7392 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7392#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 7392#64) + 0x338#64) (hx21 : rb.x21 = (rb0.sp - 7392#64) + 0x378#64)
    (hx22 : rb.x22 = (drawWord tape1 25).zeroExtend 64) (hx25 : rb.x25 = (drawWord tape1 24).zeroExtend 64)
    (hx26 : rb.x26 = (drawWord tape1 26).zeroExtend 64) (hx29 : rb.x29 = (rb0.sp - 7392#64) + 0x1c80#64)
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r32 : MachineRegs, let spF := rb0.sp - 7392#64
      r32.sp = spF → r32.x19 = sretPtr → r32.x20 = spF + 0x338#64 → r32.x21 = spF + 0x378#64 →
      r32.x22 = (drawWord tape1 25).zeroExtend 64 → r32.x23 = (drawWord tape1 27).zeroExtend 64 →
      r32.x24 = (drawWord tape1 30).zeroExtend 64 → r32.x25 = (drawWord tape1 24).zeroExtend 64 →
      r32.x26 = (drawWord tape1 26).zeroExtend 64 → r32.x27 = (drawWord tape1 28).zeroExtend 64 →
      r32.x28 = (drawWord tape1 29).zeroExtend 64 → r32.x29 = spF + 0x1c80#64 → SimdCsEq rb0 r32 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xee0#64)
        (ctx ∗ regsOwn r32 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x15f0#64) .full (drawWord tape1 31) ∗
          CoinsState pl dqTape (npAfter np1 tape1 32) (tape1.drop (4 * 32)) ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xe80#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x15f0#64) .full (drawWord tape1 27) ∗
        CoinsState pl dqTape (npAfter np1 tape1 28) (tape1.drop (4 * 28)) ∗ Keep) post := by
  have hcode := env.hcode; have _ := hcode
  have h15f0_4 : ((rb0.sp - 7392#64) + 0x15f0#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have _ := h15f0_4; intro spF
  rw [regs_eq_of_fields rb { rb with
      sp := spF, x19 := sretPtr, x20 := spF + 0x338#64, x21 := spF + 0x378#64,
      x22 := (drawWord tape1 25).zeroExtend 64, x25 := (drawWord tape1 24).zeroExtend 64,
      x26 := (drawWord tape1 26).zeroExtend 64, x29 := spF + 0x1c80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h25 := hx25) (h26 := hx26) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]
  bug02_coins4_quad ctx, env, dqTape, rb0, np1, tape1, hsimd, 0xe94, 28, 0xeac, 29, 0xec4, 30, 0xedc, 31
  sym_bind_regs rOut; exact Reaches.mono_pre (by sep_perm) (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd)

set_option maxHeartbeats 400000 in
private theorem bug02_pack_part_a_ee0_to_f48 {rb0 r32 : MachineRegs} {rem : Nat} {Keep : SepProp}
    {post : BitVec 64 → SepProp} (sretPtr : BitVec 64) (tape1 : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded bug02InitiateAtom pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7392 ≤ rb0.sp.toNat)
    (hsp : r32.sp = rb0.sp - 7392#64) (hx19 : r32.x19 = sretPtr)
    (hx20 : r32.x20 = (rb0.sp - 7392#64) + 0x338#64) (hx21 : r32.x21 = (rb0.sp - 7392#64) + 0x378#64)
    (hx22 : r32.x22 = (drawWord tape1 25).zeroExtend 64) (hx23 : r32.x23 = (drawWord tape1 27).zeroExtend 64)
    (hx24 : r32.x24 = (drawWord tape1 30).zeroExtend 64) (hx25 : r32.x25 = (drawWord tape1 24).zeroExtend 64)
    (hx26 : r32.x26 = (drawWord tape1 26).zeroExtend 64) (hx27 : r32.x27 = (drawWord tape1 28).zeroExtend 64)
    (hx28 : r32.x28 = (drawWord tape1 29).zeroExtend 64) (hx29 : r32.x29 = (rb0.sp - 7392#64) + 0x1c80#64)
    (hsimd : SimdCsEq rb0 r32)
    (hk : ∀ rMid : MachineRegs, let spF := rb0.sp - 7392#64
      rMid.sp = spF → rMid.x0 = spF + 0x9b0#64 → rMid.x1 = spF + 0xfd0#64 →
      rMid.x19 = sretPtr → rMid.x20 = spF + 0x338#64 → rMid.x21 = spF + 0x378#64 →
      rMid.x29 = spF + 0x1c80#64 → SimdCsEq rb0 rMid →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xf48#64)
        (ctx ∗ regsOwn rMid ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x3c#64) 40 ∗ ptsToUninit (spF + 0x68#64) 4 ∗
          ptsToU8 (spF + 0xfd0#64) .full ((drawWord tape1 0).truncate 8) ∗ ptsToU8 (spF + 0xfd1#64) .full ((drawWord tape1 1).truncate 8) ∗
          ptsToU8 (spF + 0xfd2#64) .full ((drawWord tape1 2).truncate 8) ∗ ptsToU8 (spF + 0xfd3#64) .full ((drawWord tape1 3).truncate 8) ∗
          ptsToU8 (spF + 0xfd4#64) .full ((drawWord tape1 4).truncate 8) ∗ ptsToU8 (spF + 0xfd5#64) .full ((drawWord tape1 5).truncate 8) ∗
          ptsToU8 (spF + 0xfd6#64) .full ((drawWord tape1 6).truncate 8) ∗ ptsToU8 (spF + 0xfd7#64) .full ((drawWord tape1 7).truncate 8) ∗
          ptsToU8 (spF + 0xfd8#64) .full ((drawWord tape1 8).truncate 8) ∗ ptsToU8 (spF + 0xfd9#64) .full ((drawWord tape1 9).truncate 8) ∗
          ptsToU8 (spF + 0xfda#64) .full ((drawWord tape1 10).truncate 8) ∗
          ptsToU8 (spF + 0xfe8#64) .full ((drawWord tape1 24).truncate 8) ∗ ptsToU8 (spF + 0xfe9#64) .full ((drawWord tape1 25).truncate 8) ∗
          ptsToU8 (spF + 0xfea#64) .full ((drawWord tape1 26).truncate 8) ∗ ptsToU8 (spF + 0xfeb#64) .full ((drawWord tape1 27).truncate 8) ∗
          ptsToU8 (spF + 0xfec#64) .full ((drawWord tape1 28).truncate 8) ∗ ptsToU8 (spF + 0xfed#64) .full ((drawWord tape1 29).truncate 8) ∗
          ptsToU8 (spF + 0xfee#64) .full ((drawWord tape1 30).truncate 8) ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xee0#64)
      (ctx ∗ regsOwn r32 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x68#64) .full (drawWord tape1 0) ∗
        ptsToU32 (spF + 0x60#64) .full (drawWord tape1 1) ∗ ptsToU32 (spF + 0x5c#64) .full (drawWord tape1 2) ∗
        ptsToU32 (spF + 0x58#64) .full (drawWord tape1 3) ∗ ptsToU32 (spF + 0x54#64) .full (drawWord tape1 4) ∗
        ptsToU32 (spF + 0x50#64) .full (drawWord tape1 5) ∗ ptsToU32 (spF + 0x4c#64) .full (drawWord tape1 6) ∗
        ptsToU32 (spF + 0x48#64) .full (drawWord tape1 7) ∗ ptsToU32 (spF + 0x44#64) .full (drawWord tape1 8) ∗
        ptsToU32 (spF + 0x40#64) .full (drawWord tape1 9) ∗ ptsToU32 (spF + 0x3c#64) .full (drawWord tape1 10) ∗
        ptsToUninit (spF + 0xfd0#64) 11 ∗ ptsToUninit (spF + 0xfe8#64) 7 ∗ Keep) post := by
  have _ := hcode; intro spF
  have hu11 : ptsToUninit (spF + 0xfd0#64) 11 =
      (ptsToUninit (spF + 0xfd0#64) 1 ∗ ptsToUninit (spF + 0xfd1#64) 1 ∗ ptsToUninit (spF + 0xfd2#64) 1 ∗
       ptsToUninit (spF + 0xfd3#64) 1 ∗ ptsToUninit (spF + 0xfd4#64) 1 ∗ ptsToUninit (spF + 0xfd5#64) 1 ∗
       ptsToUninit (spF + 0xfd6#64) 1 ∗ ptsToUninit (spF + 0xfd7#64) 1 ∗ ptsToUninit (spF + 0xfd8#64) 1 ∗
       ptsToUninit (spF + 0xfd9#64) 1 ∗ ptsToUninit (spF + 0xfda#64) 1) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0xfd0#64) [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  have hu7 : ptsToUninit (spF + 0xfe8#64) 7 =
      (ptsToUninit (spF + 0xfe8#64) 1 ∗ ptsToUninit (spF + 0xfe9#64) 1 ∗ ptsToUninit (spF + 0xfea#64) 1 ∗
       ptsToUninit (spF + 0xfeb#64) 1 ∗ ptsToUninit (spF + 0xfec#64) 1 ∗ ptsToUninit (spF + 0xfed#64) 1 ∗
       ptsToUninit (spF + 0xfee#64) 1) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0xfe8#64) [1, 1, 1, 1, 1, 1, 1]
  have hp5 : (ptsToU32 (spF + 0x3c#64) .full (drawWord tape1 10) ∗ ptsToU32 (spF + 0x40#64) .full (drawWord tape1 9) ∗
      ptsToU32 (spF + 0x44#64) .full (drawWord tape1 8) ∗ ptsToU32 (spF + 0x48#64) .full (drawWord tape1 7) ∗
      ptsToU32 (spF + 0x4c#64) .full (drawWord tape1 6) ∗ ptsToU32 (spF + 0x50#64) .full (drawWord tape1 5) ∗
      ptsToU32 (spF + 0x54#64) .full (drawWord tape1 4) ∗ ptsToU32 (spF + 0x58#64) .full (drawWord tape1 3) ∗
      ptsToU32 (spF + 0x5c#64) .full (drawWord tape1 2) ∗ ptsToU32 (spF + 0x60#64) .full (drawWord tape1 1)) ⊢
      ptsTo (spF + 0x3c#64) .full (leBytes32 (drawWord tape1 10) ++ leBytes32 (drawWord tape1 9)) ∗
      ptsTo (spF + 0x44#64) .full (leBytes32 (drawWord tape1 8) ++ leBytes32 (drawWord tape1 7)) ∗
      ptsTo (spF + 0x4c#64) .full (leBytes32 (drawWord tape1 6) ++ leBytes32 (drawWord tape1 5)) ∗
      ptsTo (spF + 0x54#64) .full (leBytes32 (drawWord tape1 4) ++ leBytes32 (drawWord tape1 3)) ∗
      ptsTo (spF + 0x5c#64) .full (leBytes32 (drawWord tape1 2) ++ leBytes32 (drawWord tape1 1)) := by
    simp only [← ptsToU32_pair_eq, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  sep_rw [Entails.of_eq hu11]; sep_rw [Entails.of_eq hu7]; refine reaches_apply_sub hp5 (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r32 { r32 with
      sp := spF, x19 := sretPtr, x20 := spF + 0x338#64, x21 := spF + 0x378#64,
      x22 := (drawWord tape1 25).zeroExtend 64, x23 := (drawWord tape1 27).zeroExtend 64,
      x24 := (drawWord tape1 30).zeroExtend 64, x25 := (drawWord tape1 24).zeroExtend 64,
      x26 := (drawWord tape1 26).zeroExtend 64, x27 := (drawWord tape1 28).zeroExtend 64,
      x28 := (drawWord tape1 29).zeroExtend 64, x29 := spF + 0x1c80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23) (h24 := hx24)
    (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]; clear hu11 hu7 hp5; sym_steps to 0xf48; sym_bind_regs rMid; dsimp only [ptsToU32]
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 10) ++ leBytes32 (drawWord tape1 9)) ((rb0.sp - 7392#64) + 0x3c#64) 8 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 8) ++ leBytes32 (drawWord tape1 7)) ((rb0.sp - 7392#64) + 0x44#64) 8 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 6) ++ leBytes32 (drawWord tape1 5)) ((rb0.sp - 7392#64) + 0x4c#64) 8 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 4) ++ leBytes32 (drawWord tape1 3)) ((rb0.sp - 7392#64) + 0x54#64) 8 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 2) ++ leBytes32 (drawWord tape1 1)) ((rb0.sp - 7392#64) + 0x5c#64) 8 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 0)) ((rb0.sp - 7392#64) + 0x68#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_)))))
  have hm3c := uninit_seg ((rb0.sp - 7392#64) + 0x3c#64) [8, 8, 8, 8, 8] (N := 40)
  exact Reaches.mono_pre (by rw [hm3c]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hk rMid rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem bug02_pack_part_b_f48_to_fa8 {rb0 rMid : MachineRegs} {rem : Nat} {Keep : SepProp}
    {post : BitVec 64 → SepProp} (sretPtr : BitVec 64) (tape1 : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded bug02InitiateAtom pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7392 ≤ rb0.sp.toNat)
    (hsp : rMid.sp = rb0.sp - 7392#64) (hx0 : rMid.x0 = (rb0.sp - 7392#64) + 0x9b0#64)
    (hx1 : rMid.x1 = (rb0.sp - 7392#64) + 0xfd0#64) (hx19 : rMid.x19 = sretPtr)
    (hx20 : rMid.x20 = (rb0.sp - 7392#64) + 0x338#64) (hx21 : rMid.x21 = (rb0.sp - 7392#64) + 0x378#64)
    (hx29 : rMid.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 rMid)
    (hk : ∀ rFac : MachineRegs, let spF := rb0.sp - 7392#64
      rFac.sp = spF → rFac.x0 = spF + 0x9b0#64 → rFac.x1 = spF + 0xfd0#64 → rFac.x8 = spF + 0x15f0#64 →
      rFac.x19 = sretPtr → rFac.x20 = spF + 0x338#64 → rFac.x21 = spF + 0x378#64 →
      rFac.x29 = spF + 0x1c80#64 → SimdCsEq rb0 rFac →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xfa8#64)
        (ctx ∗ regsOwn rFac ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 52 ∗ ptsToUninit (spF + 0x15f0#64) 4 ∗
          ptsToU8 (spF + 0xfdb#64) .full ((drawWord tape1 11).truncate 8) ∗ ptsToU8 (spF + 0xfdc#64) .full ((drawWord tape1 12).truncate 8) ∗
          ptsToU8 (spF + 0xfdd#64) .full ((drawWord tape1 13).truncate 8) ∗ ptsToU8 (spF + 0xfde#64) .full ((drawWord tape1 14).truncate 8) ∗
          ptsToU8 (spF + 0xfdf#64) .full ((drawWord tape1 15).truncate 8) ∗ ptsToU8 (spF + 0xfe0#64) .full ((drawWord tape1 16).truncate 8) ∗
          ptsToU8 (spF + 0xfe1#64) .full ((drawWord tape1 17).truncate 8) ∗ ptsToU8 (spF + 0xfe2#64) .full ((drawWord tape1 18).truncate 8) ∗
          ptsToU8 (spF + 0xfe3#64) .full ((drawWord tape1 19).truncate 8) ∗ ptsToU8 (spF + 0xfe4#64) .full ((drawWord tape1 20).truncate 8) ∗
          ptsToU8 (spF + 0xfe5#64) .full ((drawWord tape1 21).truncate 8) ∗ ptsToU8 (spF + 0xfe6#64) .full ((drawWord tape1 22).truncate 8) ∗
          ptsToU8 (spF + 0xfe7#64) .full ((drawWord tape1 23).truncate 8) ∗ ptsToU8 (spF + 0xfef#64) .full ((drawWord tape1 31).truncate 8) ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xf48#64)
      (ctx ∗ regsOwn rMid ∗ StackBelow spF rem ∗
        ptsToU32 (spF + 0x38#64) .full (drawWord tape1 11) ∗ ptsToU32 (spF + 0x34#64) .full (drawWord tape1 12) ∗
        ptsToU32 (spF + 0x30#64) .full (drawWord tape1 13) ∗ ptsToU32 (spF + 0x2c#64) .full (drawWord tape1 14) ∗
        ptsToU32 (spF + 0x28#64) .full (drawWord tape1 15) ∗ ptsToU32 (spF + 0x24#64) .full (drawWord tape1 16) ∗
        ptsToU32 (spF + 0x20#64) .full (drawWord tape1 17) ∗ ptsToU32 (spF + 0x1c#64) .full (drawWord tape1 18) ∗
        ptsToU32 (spF + 0x18#64) .full (drawWord tape1 19) ∗ ptsToU32 (spF + 0x14#64) .full (drawWord tape1 20) ∗
        ptsToU32 (spF + 0x10#64) .full (drawWord tape1 21) ∗ ptsToU32 (spF + 0x0c#64) .full (drawWord tape1 22) ∗
        ptsToU32 (spF + 0x08#64) .full (drawWord tape1 23) ∗ ptsToU32 (spF + 0x15f0#64) .full (drawWord tape1 31) ∗
        ptsToUninit (spF + 0xfdb#64) 13 ∗ ptsToUninit (spF + 0xfef#64) 1 ∗ Keep) post := by
  have _ := hcode; intro spF
  have hu13 : ptsToUninit (spF + 0xfdb#64) 13 =
      (ptsToUninit (spF + 0xfdb#64) 1 ∗ ptsToUninit (spF + 0xfdc#64) 1 ∗ ptsToUninit (spF + 0xfdd#64) 1 ∗
       ptsToUninit (spF + 0xfde#64) 1 ∗ ptsToUninit (spF + 0xfdf#64) 1 ∗ ptsToUninit (spF + 0xfe0#64) 1 ∗
       ptsToUninit (spF + 0xfe1#64) 1 ∗ ptsToUninit (spF + 0xfe2#64) 1 ∗ ptsToUninit (spF + 0xfe3#64) 1 ∗
       ptsToUninit (spF + 0xfe4#64) 1 ∗ ptsToUninit (spF + 0xfe5#64) 1 ∗ ptsToUninit (spF + 0xfe6#64) 1 ∗
       ptsToUninit (spF + 0xfe7#64) 1) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0xfdb#64) [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  have hp6 : (ptsToU32 (spF + 0x0c#64) .full (drawWord tape1 22) ∗ ptsToU32 (spF + 0x10#64) .full (drawWord tape1 21) ∗
      ptsToU32 (spF + 0x14#64) .full (drawWord tape1 20) ∗ ptsToU32 (spF + 0x18#64) .full (drawWord tape1 19) ∗
      ptsToU32 (spF + 0x1c#64) .full (drawWord tape1 18) ∗ ptsToU32 (spF + 0x20#64) .full (drawWord tape1 17) ∗
      ptsToU32 (spF + 0x24#64) .full (drawWord tape1 16) ∗ ptsToU32 (spF + 0x28#64) .full (drawWord tape1 15) ∗
      ptsToU32 (spF + 0x2c#64) .full (drawWord tape1 14) ∗ ptsToU32 (spF + 0x30#64) .full (drawWord tape1 13) ∗
      ptsToU32 (spF + 0x34#64) .full (drawWord tape1 12) ∗ ptsToU32 (spF + 0x38#64) .full (drawWord tape1 11)) ⊢
      ptsTo (spF + 0x0c#64) .full (leBytes32 (drawWord tape1 22) ++ leBytes32 (drawWord tape1 21)) ∗
      ptsTo (spF + 0x14#64) .full (leBytes32 (drawWord tape1 20) ++ leBytes32 (drawWord tape1 19)) ∗
      ptsTo (spF + 0x1c#64) .full (leBytes32 (drawWord tape1 18) ++ leBytes32 (drawWord tape1 17)) ∗
      ptsTo (spF + 0x24#64) .full (leBytes32 (drawWord tape1 16) ++ leBytes32 (drawWord tape1 15)) ∗
      ptsTo (spF + 0x2c#64) .full (leBytes32 (drawWord tape1 14) ++ leBytes32 (drawWord tape1 13)) ∗
      ptsTo (spF + 0x34#64) .full (leBytes32 (drawWord tape1 12) ++ leBytes32 (drawWord tape1 11)) := by
    simp only [← ptsToU32_pair_eq, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  sep_rw [Entails.of_eq hu13]; refine reaches_apply_sub hp6 (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rMid { rMid with
      sp := spF, x0 := spF + 0x9b0#64, x1 := spF + 0xfd0#64, x19 := sretPtr,
      x20 := spF + 0x338#64, x21 := spF + 0x378#64, x29 := spF + 0x1c80#64 }
    (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]; clear hu13 hp6; sym_steps to 0xfa8; sym_bind_regs rFac; dsimp only [ptsToU32]
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 23)) ((rb0.sp - 7392#64) + 0x08#64) 4 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 22) ++ leBytes32 (drawWord tape1 21)) ((rb0.sp - 7392#64) + 0x0c#64) 8 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 20) ++ leBytes32 (drawWord tape1 19)) ((rb0.sp - 7392#64) + 0x14#64) 8 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 18) ++ leBytes32 (drawWord tape1 17)) ((rb0.sp - 7392#64) + 0x1c#64) 8 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 16) ++ leBytes32 (drawWord tape1 15)) ((rb0.sp - 7392#64) + 0x24#64) 8 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 14) ++ leBytes32 (drawWord tape1 13)) ((rb0.sp - 7392#64) + 0x2c#64) 8 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 12) ++ leBytes32 (drawWord tape1 11)) ((rb0.sp - 7392#64) + 0x34#64) 8 rfl (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 31)) ((rb0.sp - 7392#64) + 0x15f0#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_)))))))
  have hm08 := uninit_seg ((rb0.sp - 7392#64) + 0x08#64) [4, 8, 8, 8, 8, 8, 8] (N := 52)
  exact Reaches.mono_pre (by rw [hm08]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hk rFac rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem bug02_coins_all_b84_to_fa8 {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp}
    {post : BitVec 64 → SepProp} (sretPtr np1 : BitVec 64) (tape1 : List (BitVec 8))
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat) (hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7392#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 7392#64) + 0x338#64) (hx21 : rb.x21 = (rb0.sp - 7392#64) + 0x378#64)
    (hx29 : rb.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ rFac : MachineRegs, let spF := rb0.sp - 7392#64
      rFac.sp = spF → rFac.x0 = spF + 0x9b0#64 → rFac.x1 = spF + 0xfd0#64 → rFac.x8 = spF + 0x15f0#64 →
      rFac.x19 = sretPtr → rFac.x20 = spF + 0x338#64 → rFac.x21 = spF + 0x378#64 →
      rFac.x29 = spF + 0x1c80#64 → SimdCsEq rb0 rFac →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xfa8#64)
        (ctx ∗ regsOwn rFac ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 0x5c ∗ ptsToUninit (spF + 0x68#64) 4 ∗
          ptsTo (spF + 0xfd0#64) .full (initKemCoins tape1) ∗ ptsToUninit (spF + 0x15f0#64) 4 ∗
          CoinsState pl dqTape (np1 + BitVec.ofNat 64 (min tape1.length 128)) (tape1.drop 128) ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xb84#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 0x5c ∗
        ptsToUninit (spF + 0x68#64) 4 ∗ ptsToUninit (spF + 0xfd0#64) 32 ∗ ptsToUninit (spF + 0x15f0#64) 4 ∗
        CoinsState pl dqTape np1 tape1 ∗ Keep) post := by
  intro spF
  have h08_sp : ptsToUninit (spF + 0x08#64) 0x5c =
      (ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗
       ptsToUninit (spF + 0x2c#64) 16 ∗ ptsToUninit (spF + 0x3c#64) 16 ∗ ptsToUninit (spF + 0x4c#64) 16 ∗
       ptsToUninit (spF + 0x5c#64) 8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0x08#64) [4, 16, 16, 16, 16, 16, 8]
  have hfd0_4 : ptsToUninit (spF + 0xfd0#64) 32 =
      (ptsToUninit (spF + 0xfd0#64) 11 ∗ ptsToUninit (spF + 0xfdb#64) 13 ∗
       ptsToUninit (spF + 0xfe8#64) 7 ∗ ptsToUninit (spF + 0xfef#64) 1) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0xfd0#64) [11, 13, 7, 1]
  sep_rw [Entails.of_eq h08_sp]; sep_rw [Entails.of_eq hfd0_4]; clear h08_sp hfd0_4
  let Ufe := ptsToUninit (spF + 0xfd0#64) 11 ∗ ptsToUninit (spF + 0xfdb#64) 13 ∗
    ptsToUninit (spF + 0xfe8#64) 7 ∗ ptsToUninit (spF + 0xfef#64) 1
  let B0a := ptsToU32 (spF + 0x68#64) .full (drawWord tape1 0) ∗ ptsToU32 (spF + 0x60#64) .full (drawWord tape1 1) ∗
    ptsToU32 (spF + 0x5c#64) .full (drawWord tape1 2)
  let B0b := ptsToU32 (spF + 0x58#64) .full (drawWord tape1 3) ∗ ptsToU32 (spF + 0x54#64) .full (drawWord tape1 4) ∗
    ptsToU32 (spF + 0x50#64) .full (drawWord tape1 5) ∗ ptsToU32 (spF + 0x4c#64) .full (drawWord tape1 6)
  let B8a := ptsToU32 (spF + 0x48#64) .full (drawWord tape1 7) ∗ ptsToU32 (spF + 0x44#64) .full (drawWord tape1 8) ∗
    ptsToU32 (spF + 0x40#64) .full (drawWord tape1 9) ∗ ptsToU32 (spF + 0x3c#64) .full (drawWord tape1 10)
  let B8b := ptsToU32 (spF + 0x38#64) .full (drawWord tape1 11) ∗ ptsToU32 (spF + 0x34#64) .full (drawWord tape1 12) ∗
    ptsToU32 (spF + 0x30#64) .full (drawWord tape1 13) ∗ ptsToU32 (spF + 0x2c#64) .full (drawWord tape1 14)
  let B16a := ptsToU32 (spF + 0x28#64) .full (drawWord tape1 15) ∗ ptsToU32 (spF + 0x24#64) .full (drawWord tape1 16) ∗
    ptsToU32 (spF + 0x20#64) .full (drawWord tape1 17) ∗ ptsToU32 (spF + 0x1c#64) .full (drawWord tape1 18)
  let B16b := ptsToU32 (spF + 0x18#64) .full (drawWord tape1 19) ∗ ptsToU32 (spF + 0x14#64) .full (drawWord tape1 20) ∗
    ptsToU32 (spF + 0x10#64) .full (drawWord tape1 21) ∗ ptsToU32 (spF + 0x0c#64) .full (drawWord tape1 22)
  let OutA :=
    ptsToU8 (spF + 0xfd0#64) .full ((drawWord tape1 0).truncate 8) ∗ ptsToU8 (spF + 0xfd1#64) .full ((drawWord tape1 1).truncate 8) ∗
    ptsToU8 (spF + 0xfd2#64) .full ((drawWord tape1 2).truncate 8) ∗ ptsToU8 (spF + 0xfd3#64) .full ((drawWord tape1 3).truncate 8) ∗
    ptsToU8 (spF + 0xfd4#64) .full ((drawWord tape1 4).truncate 8) ∗ ptsToU8 (spF + 0xfd5#64) .full ((drawWord tape1 5).truncate 8) ∗
    ptsToU8 (spF + 0xfd6#64) .full ((drawWord tape1 6).truncate 8) ∗ ptsToU8 (spF + 0xfd7#64) .full ((drawWord tape1 7).truncate 8) ∗
    ptsToU8 (spF + 0xfd8#64) .full ((drawWord tape1 8).truncate 8) ∗ ptsToU8 (spF + 0xfd9#64) .full ((drawWord tape1 9).truncate 8) ∗
    ptsToU8 (spF + 0xfda#64) .full ((drawWord tape1 10).truncate 8) ∗
    ptsToU8 (spF + 0xfe8#64) .full ((drawWord tape1 24).truncate 8) ∗ ptsToU8 (spF + 0xfe9#64) .full ((drawWord tape1 25).truncate 8) ∗
    ptsToU8 (spF + 0xfea#64) .full ((drawWord tape1 26).truncate 8) ∗ ptsToU8 (spF + 0xfeb#64) .full ((drawWord tape1 27).truncate 8) ∗
    ptsToU8 (spF + 0xfec#64) .full ((drawWord tape1 28).truncate 8) ∗ ptsToU8 (spF + 0xfed#64) .full ((drawWord tape1 29).truncate 8) ∗
    ptsToU8 (spF + 0xfee#64) .full ((drawWord tape1 30).truncate 8)
  refine Reaches.mono_pre (by dsimp only [spF, Ufe]; sep_perm)
    (bug02_coins_0_to_3 (rb0 := rb0) (rb := rb) (rem := rem) (dqTape := dqTape)
      (Keep := ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗
        ptsToUninit (spF + 0x2c#64) 16 ∗ ptsToUninit (spF + 0x3c#64) 16 ∗ ptsToUninit (spF + 0x4c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 env hsp0 hf_le hrem hsp hsimd fun r4 hsp4 cs4 simd4 => ?_)
  refine Reaches.mono_pre (by dsimp only [spF, B0a]; sep_perm)
    (bug02_coins_4_to_7 (rb0 := rb0) (rb := r4) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗
        ptsToUninit (spF + 0x2c#64) 16 ∗ ptsToUninit (spF + 0x3c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 env hsp0 hf_le hrem hsp4 simd4 fun r8 hsp8 cs8 simd8 => ?_); replace cs8 := coinsFrameEq_trans cs4 cs8
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b]; sep_perm)
    (bug02_coins_8_to_11 (rb0 := rb0) (rb := r8) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗
        ptsToUninit (spF + 0x2c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 env hsp0 hf_le hrem hsp8 simd8 fun r12 hsp12 cs12 simd12 => ?_); replace cs12 := coinsFrameEq_trans cs8 cs12
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a]; sep_perm)
    (bug02_coins_12_to_15 (rb0 := rb0) (rb := r12) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 env hsp0 hf_le hrem hsp12 simd12 fun r16 hsp16 cs16 simd16 => ?_); replace cs16 := coinsFrameEq_trans cs12 cs16
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a, B8b]; sep_perm)
    (bug02_coins_16_to_19 (rb0 := rb0) (rb := r16) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ B8b ∗ ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 env hsp0 hf_le hrem hsp16 simd16 fun r20 hsp20 cs20 simd20 => ?_); replace cs20 := coinsFrameEq_trans cs16 cs20
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a, B8b, B16a]; sep_perm)
    (bug02_coins_20_to_23 (rb0 := rb0) (rb := r20) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ B8b ∗ B16a ∗ ptsToUninit (spF + 0x08#64) 4 ∗ Ufe ∗ Keep)
      np1 tape1 env hsp0 hf_le hrem hsp20 simd20 fun r24 hsp24 cs24 simd24 => ?_); replace cs24 := coinsFrameEq_trans cs20 cs24
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a, B8b, B16a, B16b]; sep_perm)
    (bug02_coins_24_to_27 (rb0 := rb0) (rb := r24) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ B8b ∗ B16a ∗ B16b ∗ Ufe ∗ Keep)
      sretPtr np1 tape1 env hsp0 hf_le hrem hsp24 (cs24.1.trans hx19) (cs24.2.1.trans hx20)
      (cs24.2.2.1.trans hx21) (cs24.2.2.2.trans hx29) simd24
      fun r28 hsp28 h19_28 h20_28 h21_28 h22_28 h25_28 h26_28 h29_28 simd28 => ?_)
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (bug02_coins_28_to_31 (rb0 := rb0) (rb := r28) (rem := rem) (dqTape := dqTape)
      (Keep := ptsToU32 (spF + 0x08#64) .full (drawWord tape1 23) ∗ B0a ∗ B0b ∗ B8a ∗ B8b ∗ B16a ∗ B16b ∗ Ufe ∗ Keep)
      sretPtr np1 tape1 env hsp0 hf_le hrem hsp28 h19_28 h20_28 h21_28 h22_28 h25_28 h26_28 h29_28 simd28
      fun r32 hsp32 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 simd32 => ?_)
  let CS32 := CoinsState pl dqTape (np1 + BitVec.ofNat 64 (min tape1.length 128)) (tape1.drop 128)
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a, Ufe, CS32]; sep_perm)
    (bug02_pack_part_a_ee0_to_f48 (rb0 := rb0) (r32 := r32) (rem := rem)
      (Keep := ptsToU32 (spF + 0x08#64) .full (drawWord tape1 23) ∗ B8b ∗ B16a ∗ B16b ∗
        ptsToU32 (spF + 0x15f0#64) .full (drawWord tape1 31) ∗ ptsToUninit (spF + 0xfdb#64) 13 ∗
        ptsToUninit (spF + 0xfef#64) 1 ∗ CS32 ∗ Keep)
      sretPtr tape1 env.hcode hsp0 hf_le hsp32 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 simd32
      fun rMid hspM h0M h1M h19M h20M h21M h29M simdM => ?_)
  refine Reaches.mono_pre (by dsimp only [spF, B8b, B16a, B16b, OutA]; sep_perm)
    (bug02_pack_part_b_f48_to_fa8 (rb0 := rb0) (rMid := rMid) (rem := rem)
      (Keep := ptsToUninit (spF + 0x3c#64) 40 ∗ ptsToUninit (spF + 0x68#64) 4 ∗ OutA ∗ CS32 ∗ Keep)
      sretPtr tape1 env.hcode hsp0 hf_le hspM h0M h1M h19M h20M h21M h29M simdM
      fun rFac hspF h0 h1 h8 h19F h20F h21F h29F simdF => ?_)
  dsimp only [OutA, CS32]
  refine reaches_apply_sub (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using join_kem_coins_32 (spF + 0xfd0#64) tape1)
    (by sep_frame; exact Entails.rfl) ?_
  have hm_all := uninit_seg (spF + 0x08#64) [52, 40] (N := 0x5c)
  exact Reaches.mono_pre (by rw [hm_all]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hk rFac hspF h0 h1 h8 h19F h20F h21F h29F simdF)

/-! ## 3. `encapsulate`, `Ciphertext::serialize`, & `HandshakeKeys::derive` (`+0x0fa8..+0x1098`) -/

private theorem reaches_reset_tail_984 {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (spF ctBuf secBuf : BitVec 64) {kpkRaw ctBs ssBs : List (BitVec 8)}
    (hkpk_len : kpkRaw.length = 1568) (hct_len : ctBs.length = 1568)
    (hperm : P ⊢ (ptsToUninit (spF + 0x984#64) 0x2c ∗ ptsTo (spF + 0x9b0#64) .full kpkRaw ∗
      ptsTo (spF + 0xfd0#64) .full ctBs ∗ ptsToU64 (spF + 0x15f0#64) .full ctBuf ∗
      ptsToU64 (spF + 0x15f8#64) .full 1568#64 ∗ ptsToUninit (spF + 0x1600#64) 1552 ∗
      ptsToU128 (spF + 0x1c10#64) .full (word128OfBytesLE ssBs 0) ∗
      ptsToU128 (spF + 0x1c20#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
      ptsTo (spF + 0x1c30#64) .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
      ptsTo (spF + 0x1c50#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
      ptsToU64 (spF + 0x1c60#64) .full 128#64 ∗ ptsToUninit (spF + 0x1c68#64) 0x18) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x984#64) 0x12fc ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU64, ptsToU128]
  refine reaches_forget_ptsTo_len (bs := kpkRaw) (spF + 0x9b0#64) 1568 hkpk_len (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (bs := ctBs) (spF + 0xfd0#64) 1568 hct_len (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (bs := leBytes64 ctBuf) (spF + 0x15f0#64) 8 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bs := leBytes64 1568#64) (spF + 0x15f8#64) 8 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bs := leBytes128 (word128OfBytesLE ssBs 0)) (spF + 0x1c10#64) 16 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (bs := leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) (spF + 0x1c20#64) 16 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (bs := leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) (spF + 0x1c30#64) 32 rfl (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (bs := leBytes64 192#64 ++ leBytes64 secBuf) (spF + 0x1c50#64) 16 rfl (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len (bs := leBytes64 128#64) (spF + 0x1c60#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_))))))))
  have hm984 := uninit_seg (spF + 0x984#64) [0x2c, 1568, 1568, 8, 8, 1552, 16, 16, 32, 16, 8, 0x18] (N := 0x12fc)
  exact Reaches.mono_pre (by rw [hm984]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

set_option maxHeartbeats 600000 in
private theorem bug02_post_serialize_1028_to_1098 {Rest : SepProp} {rb0 rSer : MachineRegs}
    {rem paS saS : Nat} {post : BitVec 64 → SepProp}
    (sretPtr ctPtr ctLen ctBuf ssBuf secBuf : BitVec 64)
    (kpkRaw ctBs ssBs dh1 dh2 dh3 : List (BitVec 8))
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 128 + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : kpkRaw.length = 1568) (hct_len : ctBs.length = 1568) (hss_len : ssBs.length = 32)
    (hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hct_ne : ctBuf ≠ 0#64) (hss_ne : ssBuf ≠ 0#64) (hss_bnd : ssBuf.toNat + 32 ≤ 2 ^ 64)
    (hsp : rSer.sp = rb0.sp - 7392#64) (hx0 : rSer.x0 = ctPtr) (hx1 : rSer.x1 = ctLen)
    (hx19 : rSer.x19 = sretPtr) (hx20 : rSer.x20 = (rb0.sp - 7392#64) + 0x338#64)
    (hx21 : rSer.x21 = (rb0.sp - 7392#64) + 0x378#64) (hx25 : rSer.x25 = ctBuf)
    (hx26 : rSer.x26 = ssBuf) (hx29 : rSer.x29 = (rb0.sp - 7392#64) + 0x1c80#64)
    (hsimd : SimdCsEq rb0 rSer)
    (hok : ∀ rEnd : MachineRegs, let spF := rb0.sp - 7392#64
      let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
      rEnd.sp = spF → rEnd.x19 = sretPtr → rEnd.x20 = spF + 0x338#64 →
      rEnd.x21 = spF + 0x378#64 → rEnd.x29 = spF + 0x1c80#64 → SimdCsEq rb0 rEnd →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1098#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          HandshakeKeysAt (spF + 0x920#64) .full rk ck pqrKey ∗
          ptsToUninit (spF + 0x984#64) 0x12fc ∗ m.Heap paS saS ∗ Rest) post) :
    let spF := rb0.sp - 7392#64
    let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1028#64)
      (ctx ∗ regsOwn rSer ∗ StackBelow spF rem ∗ ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x58 ∗
        ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x68#64) 8 ∗
        ptsToUninit (spF + 0x920#64) 100 ∗ ptsToUninit (spF + 0x984#64) 0x2c ∗
        ptsTo (spF + 0x9b0#64) .full kpkRaw ∗ ptsTo (spF + 0xfd0#64) .full ctBs ∗
        ptsToU64 (spF + 0x15f0#64) .full ctBuf ∗ ptsToU64 (spF + 0x15f8#64) .full 1568#64 ∗
        ptsToUninit (spF + 0x1600#64) 1552 ∗
        ptsToU128 (spF + 0x1c10#64) .full (word128OfBytesLE ssBs 0) ∗
        ptsToU128 (spF + 0x1c20#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
        ptsTo (spF + 0x1c30#64) .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
        ptsTo (spF + 0x1c50#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c60#64) .full 128#64 ∗ ptsToUninit (spF + 0x1c68#64) 0x18 ∗
        ptsToUninit ctBuf 1568 ∗ m.Block ctBuf 1568 ∗
        ptsTo ssBuf .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
        m.Block ssBuf 32 ∗ ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + 128#64) 64 ∗
        m.Block secBuf 192 ∗ m.Heap paS saS ∗ Rest) post := by
  have hcode := env.hcode
  have _ := hcode; have _ := hsp0; have _ := hf_le; have _ := hrem
  have _ := hct_ne; have _ := hss_ne; have _ := hss_bnd; have _ := hsec_ne; have _ := hsec_bnd
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x1038
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x106c
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x1080
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x1094
  intro spF secPrefix
  rw [regs_eq_of_fields rSer { rSer with
      sp := spF, x0 := ctPtr, x1 := ctLen, x19 := sretPtr, x20 := spF + 0x338#64,
      x21 := spF + 0x378#64, x25 := ctBuf, x26 := ssBuf, x29 := spF + 0x1c80#64 }
    (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h25 := hx25)
    (h26 := hx26) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]
  refine reaches_merge_uninit ((rb0.sp - 7392#64) + 0x60#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd]; sym_steps to 0x1038
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (bug02_dealloc_ok env ctBuf 1568 paS saS); have hcsF1 := ‹CalleeSavedPreserved _ _›
  have hsec_uninit : ptsToUninit (secBuf + 128#64) 64 =
      (ptsToUninit (secBuf + 128#64) 32 ∗ ptsToUninit (secBuf + 160#64) 32) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToUninit_add (addr := secBuf + 128#64) (m := 32) (n := 32) (by decide)
  sep_rw [Entails.of_eq hsec_uninit]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x106c
  sep_rw [Entails.of_eq (show ptsTo ssBuf .full
      (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) =
      ptsTo ssBuf .full ssBs by rw [← ptsToU128_pair_eq, ← split32_16_16 ssBuf hss_len])]
  refine reaches_forget_ptsTo_len (bs := ssBs) ssBuf 32 hss_len (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (bug02_dealloc_ok env ssBuf 32 paS saS); have hcsF2 := ‹CalleeSavedPreserved _ _›
  have hsec_join : (ptsTo secBuf .full secPrefix ∗ ptsTo (secBuf + 128#64) .full
      (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0))) =
      ptsTo secBuf .full (initBuildSecrets dh1 dh2 dh3 none ssBs) := by
    rw [← ptsToU128_pair_eq, ← split32_16_16 _ hss_len]
    have ha := (ptsTo_append (addr := secBuf) (dq := .full) (bs1 := secPrefix) (bs2 := ssBs)
      (by rw [hss_len, hsec_len]; decide)).symm
    rw [hsec_len] at ha
    simpa only [initBuildSecrets, Option.getD_none, List.append_nil] using ha
  sep_rw [Entails.of_eq hsec_join]
  have hsecrets_len : (initBuildSecrets dh1 dh2 dh3 none ssBs).length = 160 := by
    simp only [initBuildSecrets, Option.getD_none, List.append_nil, List.length_append]
    simp only [List.length_append] at hsec_len; omega
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x1080; sym_bind_regs rDer
  rw [regs_eq_of_fields rDer { rDer with x1 := BitVec.ofNat 64 (initBuildSecrets dh1 dh2 dh3 none ssBs).length }
    (h1 := by dsimp only [rDer]; rw [hsecrets_len])]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (env.handshake_keys_derive_ok ((rb0.sp - 7392#64) + 0x920#64) secBuf .full
    (initBuildSecrets dh1 dh2 dh3 none ssBs) paS saS)
  have hcsD := ‹CalleeSavedPreserved _ _›
  refine reaches_forget_ptsTo_len (bs := initBuildSecrets dh1 dh2 dh3 none ssBs) secBuf 160 hsecrets_len
    (by sep_frame; exact Entails.rfl)
    (reaches_merge_uninit secBuf 160 32 (by decide) (by sep_frame; exact Entails.rfl) ?_)
  simp only [Nat.reduceAdd]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x1094
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (bug02_dealloc_ok env secBuf 192 paS saS); have hcsF3 := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rEnd
  refine reaches_reset_tail_984 (rb0.sp - 7392#64) ctBuf secBuf hkpk_len hct_len (by sep_frame; exact Entails.rfl)
    (reaches_merge_uninit (rb0.sp - 7392#64) 8 0x58 (by decide) (by sep_frame; exact Entails.rfl) ?_)
  simp only [Nat.reduceAdd, ← ptsToU64_pair_eq ((rb0.sp - 7392#64) + 0x60#64), BitVec.add_assoc, BitVec.reduceAdd]
  exact Reaches.mono_pre (by sep_perm)
    (hok rEnd rfl rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15
        (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsF1)) hcsF2)) hcsD)) hcsF3))

set_option maxHeartbeats 600000 in
private theorem bug02_encaps_fa8_to_1028 {KeepEnc : SepProp} {rb0 rFac : MachineRegs}
    {rem pa3 sa3 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (kpkRaw tape1 : List (BitVec 8))
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : kpkRaw.length = 1568) (hterm : Kyber1024EncapsTerminates kpkRaw)
    (hpa3 : 623616 ≤ pa3) (hsa3 : 96 ≤ sa3)
    (hF_sp : rFac.sp = rb0.sp - 7392#64) (hF_0 : rFac.x0 = (rb0.sp - 7392#64) + 0x9b0#64)
    (hF_1 : rFac.x1 = (rb0.sp - 7392#64) + 0xfd0#64) (hF_8 : rFac.x8 = (rb0.sp - 7392#64) + 0x15f0#64)
    (hF_19 : rFac.x19 = sretPtr) (hF_20 : rFac.x20 = (rb0.sp - 7392#64) + 0x338#64)
    (hF_21 : rFac.x21 = (rb0.sp - 7392#64) + 0x378#64) (hF_29 : rFac.x29 = (rb0.sp - 7392#64) + 0x1c80#64)
    (hF_simd : SimdCsEq rb0 rFac)
    (hokEnc : ∀ (ctPtr ctLen ctBuf ssBuf : BitVec 64) paS saS (rSer : MachineRegs),
      let spF := rb0.sp - 7392#64
      let (ctBs, ssBs) := pops.kyberEncaps kpkRaw (initKemCoins tape1)
      ctBs.length = 1568 → ssBs.length = 32 →
      ctBuf ≠ 0#64 → ssBuf ≠ 0#64 → ssBuf.toNat + 32 ≤ 2 ^ 64 →
      pa3 - 623616 ≤ paS → sa3 - 96 ≤ saS →
      rSer.sp = spF → rSer.x0 = ctPtr → rSer.x1 = ctLen → rSer.x19 = sretPtr →
      rSer.x20 = spF + 0x338#64 → rSer.x21 = spF + 0x378#64 → rSer.x25 = ctBuf →
      rSer.x26 = ssBuf → rSer.x29 = spF + 0x1c80#64 → SimdCsEq rb0 rSer →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1028#64)
        (ctx ∗ regsOwn rSer ∗ StackBelow spF rem ∗ ptsTo (spF + 0x9b0#64) .full kpkRaw ∗
          ptsTo (spF + 0xfd0#64) .full ctBs ∗ ptsToU64 (spF + 0x15f0#64) .full ctBuf ∗
          ptsToU64 (spF + 0x15f8#64) .full 1568#64 ∗ ptsToUninit (spF + 0x1600#64) 1552 ∗
          ptsToU128 (spF + 0x1c10#64) .full (word128OfBytesLE ssBs 0) ∗
          ptsToU128 (spF + 0x1c20#64) .full (word128OfBytesLE (ssBs.drop 16) 0) ∗
          ptsTo (spF + 0x1c30#64) .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ ptsToUninit ctBuf 1568 ∗ m.Block ctBuf 1568 ∗
          ptsTo ssBuf .full (leBytes128 (word128OfBytesLE ssBs 0) ++ leBytes128 (word128OfBytesLE (ssBs.drop 16) 0)) ∗
          m.Block ssBuf 32 ∗ m.Heap paS saS ∗ KeepEnc) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xfa8#64)
      (ctx ∗ regsOwn rFac ∗ StackBelow spF rem ∗ ptsTo (spF + 0x9b0#64) .full kpkRaw ∗
        ptsTo (spF + 0xfd0#64) .full (initKemCoins tape1) ∗ ptsToUninit (spF + 0xff0#64) 0x600 ∗
        ptsToUninit (spF + 0x15f0#64) 4 ∗ ptsToUninit (spF + 0x15f4#64) 1596 ∗
        ptsToUninit (spF + 0x1c30#64) 32 ∗ m.Heap pa3 sa3 ∗ KeepEnc) post := by
  have hcode := env.hcode
  have _ := hcode; have _ := hsp0; have _ := hf_le; have _ := hrem; have _ := hterm
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0xfa8
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0xfbc
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0xfcc
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0xfd8
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0xfec
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0xff8
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x1010
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x1024
  intro spF; dsimp only [spF]
  refine reaches_merge_uninit ((rb0.sp - 7392#64) + 0x15f0#64) 4 1596 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  simp only [Nat.reduceAdd]
  rw [regs_eq_of_fields rFac { rFac with
      sp := rb0.sp - 7392#64, x0 := (rb0.sp - 7392#64) + 0x9b0#64, x1 := (rb0.sp - 7392#64) + 0xfd0#64,
      x8 := (rb0.sp - 7392#64) + 0x15f0#64, x19 := sretPtr, x20 := (rb0.sp - 7392#64) + 0x338#64,
      x21 := (rb0.sp - 7392#64) + 0x378#64, x29 := (rb0.sp - 7392#64) + 0x1c80#64 }
    (h0 := hF_0) (h1 := hF_1) (h8 := hF_8) (h19 := hF_19) (h20 := hF_20) (h21 := hF_21) (h29 := hF_29) (hsp := hF_sp)]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (env.kyber_encaps_ok ((rb0.sp - 7392#64) + 0x15f0#64) ((rb0.sp - 7392#64) + 0x9b0#64)
    ((rb0.sp - 7392#64) + 0xfd0#64) .full .full kpkRaw (initKemCoins tape1))
  have hcsE := ‹CalleeSavedPreserved _ _›
  let ctBs := (pops.kyberEncaps kpkRaw (initKemCoins tape1)).1
  let ssBs := (pops.kyberEncaps kpkRaw (initKemCoins tape1)).2
  obtain ⟨hct_len0, hss_len0⟩ := env.encaps_len kpkRaw (initKemCoins tape1) hkpk_len (initKemCoins_length tape1)
  have hct_len : ctBs.length = 1568 := hct_len0
  have hss_len : ssBs.length = 32 := hss_len0
  have h15f0_sp : ptsTo ((rb0.sp - 7392#64) + 0x15f0#64) .full (ctBs ++ ssBs) =
      (ptsTo ((rb0.sp - 7392#64) + 0x15f0#64) .full ctBs ∗ ptsTo ((rb0.sp - 7392#64) + 0x1c10#64) .full ssBs) := by
    have ha := ptsTo_append (addr := (rb0.sp - 7392#64) + 0x15f0#64) (dq := .full)
      (bs1 := ctBs) (bs2 := ssBs) (by omega)
    rw [show BitVec.ofNat 64 ctBs.length = 0x620#64 by rw [hct_len],
      show ((rb0.sp - 7392#64) + 0x15f0#64) + 0x620#64 = (rb0.sp - 7392#64) + 0x1c10#64 by bv_omega] at ha
    exact ha
  sep_rw [Entails.of_eq h15f0_sp]
  refine reaches_forget_ptsTo_len (bs := initKemCoins tape1) ((rb0.sp - 7392#64) + 0xfd0#64) 32 (initKemCoins_length tape1)
    (by sep_frame; exact Entails.rfl)
    (reaches_merge_uninit ((rb0.sp - 7392#64) + 0xfd0#64) 32 0x600 (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
  simp only [Nat.reduceAdd]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0xfbc; sym_bind_regs rMcCt
  have hdst_mc1 : rMcCt.x0.toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 := by dsimp only [rMcCt]; bv_omega
  have hsrc_mc1 : rMcCt.x1.toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 := by dsimp only [rMcCt]; bv_omega
  have hlen_mc1 : ctBs.length = (1568#64 : BitVec 64).toNat := hct_len
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (bug02_memcpy_uninit_ok env .full ctBs); have hcsMc1 := ‹CalleeSavedPreserved _ _›
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split32_16_16 ((rb0.sp - 7392#64) + 0x1c10#64) hss_len)]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0xfcc
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (bug02_rust_no_alloc_shim_ok env); have hcsS1 := ‹CalleeSavedPreserved _ _›
  sym_steps to 0xfd8; sym_bind_regs rReq1; rw [regs_eq_of_fields rReq1 { rReq1 with x0 := 32#64, x1 := 1#64 } (h0 := rfl) (h1 := rfl)]
  have hc32 : mallocPhysCost 32 ≤ 207872 ∧ mallocSlotsCost 32 ≤ 32 := ⟨mallocPhysCost_le_of_le_1600 (by decide), mallocSlotsCost_le_32 32⟩
  have hc1568 : mallocPhysCost 1568 ≤ 207872 ∧ mallocSlotsCost 1568 ≤ 32 := ⟨mallocPhysCost_le_of_le_1600 (by decide), mallocSlotsCost_le_32 1568⟩
  have hc1569 : mallocPhysCost 1569 ≤ 207872 ∧ mallocSlotsCost 1569 ≤ 32 := ⟨mallocPhysCost_le_of_le_1600 (by decide), mallocSlotsCost_le_32 1569⟩
  have hpa_32 : mallocPhysCost 32 ≤ pa3 := by omega
  have hsa_32 : mallocSlotsCost 32 ≤ sa3 := by omega
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (bug02_rust_alloc_ok env pa3 sa3); have hcsA1 := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hss_ne, _, _, hss_bnd0⟩
  have hss_bnd : _ + 32 ≤ 2 ^ 64 := Nat.add_le_add_right hss_bnd0 32
  let pa3a := pa3 - mallocPhysCost 32; let sa3a := sa3 - mallocSlotsCost 32
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_branch hz1
  · exact False.elim (hss_ne (beq_iff_eq.mp hz1))
  · sym_steps to 0xfec; sym_bind_regs rSs
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (bug02_rust_no_alloc_shim_ok env); have hcsS2 := ‹CalleeSavedPreserved _ _›
    sym_steps to 0xff8; sym_bind_regs rReq2; rw [regs_eq_of_fields rReq2 { rReq2 with x0 := 1568#64, x1 := 1#64 } (h0 := rfl) (h1 := rfl)]
    have hpa_1568 : mallocPhysCost 1568 ≤ pa3a := by omega
    have hsa_1568 : mallocSlotsCost 1568 ≤ sa3a := by omega
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (bug02_rust_alloc_ok env pa3a sa3a); have hcsA2 := ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hct_ne, _, _, hct_bnd0⟩
    have hct_bnd : _ + 1568 ≤ 2 ^ 64 := Nat.add_le_add_right hct_bnd0 1568
    let pa3b := pa3a - mallocPhysCost 1568; let sa3b := sa3a - mallocSlotsCost 1568
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_branch hz2
    · exact False.elim (hct_ne (beq_iff_eq.mp hz2))
    · sym_steps to 0x1010; sym_bind_regs rMc2
      have hmc2_ne : rMc2.x0 ≠ 0#64 := hct_ne
      have hdst_mc2 : rMc2.x0.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by rw [hct_len]; exact hct_bnd
      have hsrc_mc2 : rMc2.x1.toNat + (BitVec.ofNat 64 ctBs.length).toNat ≤ 2 ^ 64 := by dsimp only [rMc2]; simp [hct_len]; bv_omega
      have hlen_mc2 : ctBs.length = (BitVec.ofNat 64 ctBs.length).toNat := by simp [hct_len]
      rw [regs_eq_of_fields rMc2 { rMc2 with x2 := BitVec.ofNat 64 ctBs.length } (h2 := by dsimp only [rMc2]; simp [hct_len])]
      (apply reaches_clean_ctx ctx; (case h => infer_instance))
      sym_call (bug02_memcpy_uninit_ok env .full ctBs); have hcsMc2 := ‹CalleeSavedPreserved _ _›
      refine reaches_forget_ptsTo_len (bs := ctBs) ((rb0.sp - 7392#64) + 0x15f0#64) 1568 hct_len
        (by sep_frame; exact Entails.rfl) ?_
      have h15f0_hdr : ptsToUninit ((rb0.sp - 7392#64) + 0x15f0#64) 1568 =
          (ptsToUninit ((rb0.sp - 7392#64) + 0x15f0#64) 8 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x15f8#64) 8 ∗
           ptsToUninit ((rb0.sp - 7392#64) + 0x1600#64) 1552) := by
        simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
          uninit_seg ((rb0.sp - 7392#64) + 0x15f0#64) [8, 8, 1552]
      sep_rw [Entails.of_eq h15f0_hdr]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
      sym_steps to 0x1024
      have hser_pa : mallocPhysCost 1569 ≤ pa3b := by omega
      have hser_sa : mallocSlotsCost 1569 ≤ sa3b := by omega
      (apply reaches_clean_ctx ctx; (case h => infer_instance))
      sym_call (bug02_kem_ct_serialize_borrowed_ok env ((rb0.sp - 7392#64) + 0x15f0#64) rMc2.x0 hct_len pa3b sa3b)
      have hcsSer := ‹CalleeSavedPreserved _ _›; sym_bind_regs rSer
      refine reaches_forget_ptsTo_len (bs := ctBs) rMc2.x0 1568 hct_len (by sep_frame; exact Entails.rfl) ?_
      have hsimd_ser : SimdCsEq rb0 rSer :=
        simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15
          (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15
            (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hF_simd) hcsE)) hcsMc1)) hcsS1)) hcsA1)) hcsS2)) hcsA2)) hcsMc2)) hcsSer
      exact Reaches.mono_pre (by sep_perm)
        (hokEnc rSer.x0 rSer.x1 rMc2.x0 rSs.x26 (pa3b - mallocPhysCost 1569) (sa3b - mallocSlotsCost 1569) rSer
          hct_len hss_len hmc2_ne hss_ne hss_bnd (by omega) (by omega)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd_ser)

/-! ## 4. Rearrange Keys, `sendKp`, `RootKey::create_chain`, & `spqr::initial_state` (`+0x1098..+0x12e4`) -/

set_option maxHeartbeats 400000 in
private theorem bug02_rearrange_keys_1098_to_1110 {Rest : SepProp} {rb0 r8 : MachineRegs}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (sretPtr np2 : BitVec 64) {dqTape : Dfrac} (rk pqrKey tape2 : List (BitVec 8)) (ck : ChainKey)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat) (hrem : 80 ≤ rem)
    (hsp : r8.sp = rb0.sp - 7392#64) (hx19 : r8.x19 = sretPtr)
    (hx20 : r8.x20 = (rb0.sp - 7392#64) + 0x338#64) (hx21 : r8.x21 = (rb0.sp - 7392#64) + 0x378#64)
    (hx29 : r8.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 r8)
    (hk : ∀ (rA : MachineRegs), let spF := rb0.sp - 7392#64
      let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32); let tape3 := tape2.drop 32
      rk.length = 32 → pqrKey.length = 32 → rA.sp = spF → rA.x19 = sretPtr →
      rA.x20 = spF + 0x338#64 → rA.x21 = spF + 0x378#64 → rA.x25 = spF + 0x8a0#64 →
      rA.x29 = spF + 0x1c80#64 → SimdCsEq rb0 rA →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1110#64)
        (ctx ∗ regsOwn rA ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x5e0#64) 0x2c0 ∗
          ptsTo (spF + 0x8a0#64) .full rk ∗ ChainKeyAt (spF + 0x8c0#64) .full ck ∗
          ptsToUninit (spF + 0x8e4#64) 0x0c ∗ ptsTo (spF + 0x8f0#64) .full pqrKey ∗
          ptsToUninit (spF + 0x910#64) 0xce0 ∗ ptsTo (spF + 0x15f0#64) .full (coinsDraw tape2 32).1 ∗
          ptsToUninit (spF + 0x1610#64) 0x670 ∗ CoinsState pl dqTape np3 tape3 ∗ Rest) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1098#64)
      (ctx ∗ regsOwn r8 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x5e0#64) 0x340 ∗
        HandshakeKeysAt (spF + 0x920#64) .full rk ck pqrKey ∗
        ptsToUninit (spF + 0x984#64) 0x12fc ∗ CoinsState pl dqTape np2 tape2 ∗ Rest) post := by
  have hcode := env.hcode; have hv := env.hpl.no_veneers bug02InitiateAtom.id 0x110c
  have _ := hcode; have _ := hv; have _ := hrem; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; dsimp only [HandshakeKeysAt, ChainKeyAt]; sym_open_inv as ⟨_, hrk32, hpqr32⟩
  have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h5e0_sp : ptsToUninit (spF + 0x5e0#64) 0x340 =
      (ptsToUninit (spF + 0x5e0#64) 0x2a0 ∗ ptsToUninit (spF + 0x880#64) 16 ∗ ptsToUninit (spF + 0x890#64) 8 ∗
       ptsToUninit (spF + 0x898#64) 8 ∗ ptsToUninit (spF + 0x8a0#64) 8 ∗ ptsToUninit (spF + 0x8a8#64) 16 ∗
       ptsToUninit (spF + 0x8b8#64) 8 ∗ ptsToUninit (spF + 0x8c0#64) 16 ∗ ptsToUninit (spF + 0x8d0#64) 16 ∗
       ptsToUninit (spF + 0x8e0#64) 4 ∗ ptsToUninit (spF + 0x8e4#64) 0x0c ∗ ptsToUninit (spF + 0x8f0#64) 8 ∗
       ptsToUninit (spF + 0x8f8#64) 16 ∗ ptsToUninit (spF + 0x908#64) 8 ∗ ptsToUninit (spF + 0x910#64) 0x10) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0x5e0#64) [0x2a0, 16, 8, 8, 8, 16, 8, 16, 16, 4, 0x0c, 8, 16, 8, 0x10]
  have h984_sp : ptsToUninit (spF + 0x984#64) 0x12fc =
      (ptsToUninit (spF + 0x984#64) 0xc6c ∗ ptsToUninit (spF + 0x15f0#64) 16 ∗
       ptsToUninit (spF + 0x1600#64) 16 ∗ ptsToUninit (spF + 0x1610#64) 0x670) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0x984#64) [0xc6c, 16, 16, 0x670]
  sep_rw [Entails.of_eq h5e0_sp]; sep_rw [Entails.of_eq h984_sp]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split32_8_16_8 (spF + 0x920#64) hrk32)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split32_8_16_8 (spF + 0x940#64) hpqr32)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split32_16_16 (spF + 0x960#64) hck32)]
  rw [regs_eq_of_fields r8 { r8 with sp := spF, x19 := sretPtr, x20 := spF + 0x338#64, x21 := spF + 0x378#64, x29 := spF + 0x1c80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]; sym_steps to 0x110c
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7392#64) + 0x8a0#64) hrk32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7392#64) + 0x8f0#64) hpqr32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_16_16 ((rb0.sp - 7392#64) + 0x8c0#64) hck32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7392#64) + 0x920#64) hrk32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_8_16_8 ((rb0.sp - 7392#64) + 0x940#64) hpqr32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_16_16 ((rb0.sp - 7392#64) + 0x960#64) hck32).symm)]
  have hfold_ck : (ptsTo ((rb0.sp - 7392#64) + 0x8c0#64) .full (keyToBytes32 ck.key) ∗
      ptsToU32 ((rb0.sp - 7392#64) + 0x8e0#64) .full ck.index) ⊢ ChainKeyAt ((rb0.sp - 7392#64) + 0x8c0#64) .full ck := by
    dsimp only [ChainKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_ck (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_at ((rb0.sp - 7392#64) + 0x880#64) 16 (by sep_frame; exact Entails.rfl) rfl
      (reaches_forget_u64 ((rb0.sp - 7392#64) + 0x890#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_at ((rb0.sp - 7392#64) + 0x920#64) 32 (by sep_frame; exact Entails.rfl) hrk32
          (reaches_forget_ptsTo_at ((rb0.sp - 7392#64) + 0x940#64) 32 (by sep_frame; exact Entails.rfl) hpqr32
            (reaches_forget_ptsTo_at ((rb0.sp - 7392#64) + 0x960#64) 32 (by sep_frame; exact Entails.rfl) hck32
              (reaches_forget_u32 ((rb0.sp - 7392#64) + 0x980#64) _ (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_at ((rb0.sp - 7392#64) + 0x15f0#64) 16 (by sep_frame; exact Entails.rfl) rfl
                  (reaches_forget_ptsTo_at ((rb0.sp - 7392#64) + 0x1600#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_))))))))
  have hm_all : ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x2a0 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x880#64) 16 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0x890#64) 8 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x898#64) 8 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0x910#64) 0x10 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x920#64) 32 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0x940#64) 32 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x960#64) 32 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0x980#64) 4 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x984#64) 0xc6c ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0x15f0#64) 16 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x1600#64) 16 ⊢
      ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x2c0 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x910#64) 0xce0 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0x15f0#64) 32 := by
    rw [uninit_seg ((rb0.sp - 7392#64) + 0x5e0#64) [0x2a0, 16, 8, 8] (N := 0x2c0),
      uninit_seg ((rb0.sp - 7392#64) + 0x910#64) [0x10, 32, 32, 32, 4, 0xc6c] (N := 0xce0),
      uninit_seg ((rb0.sp - 7392#64) + 0x15f0#64) [16, 16] (N := 32)]
    dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hm_all (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (bug02_coins_fill_uninit_drop_ok env dqTape ((rb0.sp - 7392#64) + 0x15f0#64) np2 32 tape2)
  have hcsC := ‹CalleeSavedPreserved _ _›; sym_bind_regs rA; rw [drop_min_length_eq tape2 32]
  exact Reaches.mono_pre (by sep_perm) (hk rA hrk32 hpqr32 rfl rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsC))

set_option maxHeartbeats 600000 in
private theorem bug02_sendkp_and_chain_1110_to_1188 {Rest : SepProp} {rb0 rA : MachineRegs}
    {rem pa4 sa4 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (rk tape2 : List (BitVec 8)) (theirRk : PublicKey)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat) (hrem : pops.callStack ≤ rem)
    (hrk32 : rk.length = 32) (hpa : pops.callPhys ≤ pa4) (hsa : pops.callSlots ≤ sa4)
    (hsp : rA.sp = rb0.sp - 7392#64) (hx19 : rA.x19 = sretPtr)
    (hx20 : rA.x20 = (rb0.sp - 7392#64) + 0x338#64) (hx21 : rA.x21 = (rb0.sp - 7392#64) + 0x378#64)
    (hx25 : rA.x25 = (rb0.sp - 7392#64) + 0x8a0#64) (hx29 : rA.x29 = (rb0.sp - 7392#64) + 0x1c80#64)
    (hsimd : SimdCsEq rb0 rA)
    (hk : ∀ pa5 sa5 (rB : MachineRegs), let spF := rb0.sp - 7392#64
      let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
      pa4 - pops.callPhys ≤ pa5 → sa4 - pops.callSlots ≤ sa5 →
      rB.sp = spF → rB.x19 = sretPtr → rB.x20 = spF + 0x338#64 → rB.x21 = spF + 0x378#64 →
      rB.x22 = spF + 0xfd0#64 → rB.x23 = spF + 0x9b0#64 → rB.x25 = spF + 0x8a0#64 →
      rB.x26 = spF + 0x15f0#64 → rB.x29 = spF + 0x1c80#64 → SimdCsEq rb0 rB →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1188#64)
        (ctx ∗ regsOwn rB ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x70#64) .full (spF + 0x3f8#64) ∗
          PublicKeyAt (spF + 0x3f8#64) .full theirRk ∗ ptsToUninit (spF + 0x8a0#64) 32 ∗
          ptsToUninit (spF + 0x910#64) 0xa0 ∗ KeyPairAt (spF + 0x9b0#64) .full sendKp ∗
          ptsToUninit (spF + 0x9f0#64) 0xc00 ∗
          CreateChainResultOwn m.Block (spF + 0x15f0#64) .full (pops.createChainEval rk theirRk sendKp.privateKey) ∗
          ptsToUninit (spF + 0x1638#64) 0x648 ∗ m.Heap pa5 sa5 ∗ Rest) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x1110#64)
      (ctx ∗ regsOwn rA ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x70#64) .full (spF + 0x3f8#64) ∗
        PublicKeyAt (spF + 0x3f8#64) .full theirRk ∗ ptsTo (spF + 0x8a0#64) .full rk ∗
        ptsToUninit (spF + 0x910#64) 0xce0 ∗ ptsTo (spF + 0x15f0#64) .full (coinsDraw tape2 32).1 ∗
        ptsToUninit (spF + 0x1610#64) 0x670 ∗ m.Heap pa4 sa4 ∗ Rest) post := by
  intro spF
  have hbnds : spF.toNat % 16 = 0 ∧ (spF + 0x9b0#64).toNat + 64 ≤ 2 ^ 64 ∧
      (spF + 0x9d0#64).toNat + 32 ≤ 2 ^ 64 ∧ spF + 0x8a0#64 ≠ 0#64 := by
    clear hk env hsp hx19 hx20 hx21 hx25 hx29 hsimd; dsimp only [spF]; exact ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
  rcases hbnds with ⟨hspF_al, h9b0_64, h9d0_32, h8a0_ne⟩
  have hcode := env.hcode
  have _ := hcode; have _ := hrem; have _ := hpa; have _ := hsa; have _ := hspF_al; have _ := h8a0_ne
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x1154
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x116c
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x1184
  have h32 : (coinsDraw tape2 32).1.length = 32 := coinsDraw_fst_length tape2 32
  obtain ⟨b0, mid30, b31, hl30, hsplit32, hcl_eq⟩ := clampScalarBytes_split32 h32
  have hsplit_3 : ∀ (x0 x31 : BitVec 8), ptsTo (spF + 0x15f0#64) .full ([x0] ++ mid30 ++ [x31]) =
      (ptsToU8 (spF + 0x15f0#64) .full x0 ∗ ptsTo (spF + 0x15f1#64) .full mid30 ∗ ptsToU8 (spF + 0x160f#64) .full x31) := fun x0 x31 => by
    dsimp only [ptsToU8]
    have a1 := ptsTo_append (addr := spF + 0x15f0#64) (dq := .full) (bs1 := [x0]) (bs2 := mid30 ++ [x31]) (by simp [hl30])
    have a2 := ptsTo_append (addr := spF + 0x15f1#64) (dq := .full) (bs1 := mid30) (bs2 := [x31]) (by simp [hl30])
    rw [show BitVec.ofNat 64 ([x0] : List (BitVec 8)).length = 1#64 from rfl,
      show (spF + 0x15f0#64) + 1#64 = spF + 0x15f1#64 by clear hk env; dsimp only [spF]; bv_omega] at a1
    rw [show BitVec.ofNat 64 mid30.length = 30#64 by simp [hl30],
      show (spF + 0x15f1#64) + 30#64 = spF + 0x160f#64 by clear hk env; dsimp only [spF]; bv_omega] at a2
    rw [List.append_assoc, a1, a2]
  have h15f0_sp : ptsTo (spF + 0x15f0#64) .full (coinsDraw tape2 32).1 =
      (ptsToU8 (spF + 0x15f0#64) .full b0 ∗ ptsTo (spF + 0x15f1#64) .full mid30 ∗ ptsToU8 (spF + 0x160f#64) .full b31) := by
    rw [hsplit32]; exact hsplit_3 b0 b31
  have h910_sp : ptsToUninit (spF + 0x910#64) 0xce0 =
      (ptsToUninit (spF + 0x910#64) 0xa0 ∗ ptsToUninit (spF + 0x9b0#64) 32 ∗ ptsToUninit (spF + 0x9d0#64) 16 ∗
       ptsToUninit (spF + 0x9e0#64) 16 ∗ ptsToUninit (spF + 0x9f0#64) 0x5e0 ∗ ptsToUninit (spF + 0xfd0#64) 16 ∗
       ptsToUninit (spF + 0xfe0#64) 16 ∗ ptsToUninit (spF + 0xff0#64) 0x600) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0x910#64) [0xa0, 32, 16, 16, 0x5e0, 16, 16, 0x600]
  dsimp only [spF] at h15f0_sp h910_sp h9b0_64 h9d0_32 hsplit_3
  sep_rw [Entails.of_eq h15f0_sp]; sep_rw [Entails.of_eq h910_sp]
  rw [regs_eq_of_fields rA { rA with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x20 := (rb0.sp - 7392#64) + 0x338#64,
      x21 := (rb0.sp - 7392#64) + 0x378#64, x25 := (rb0.sp - 7392#64) + 0x8a0#64, x29 := (rb0.sp - 7392#64) + 0x1c80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h25 := hx25) (h29 := hx29) (hsp := hsp)]
  sym_steps to 0x1144
  have hjoin_cl : ∀ (v0 v31 : BitVec 8), v0 = b0 &&& 0xf8#8 → v31 = (b31 &&& 0x7f#8) ||| 0x40#8 →
      (ptsToU8 ((rb0.sp - 7392#64) + 0x15f0#64) .full v0 ∗ ptsTo ((rb0.sp - 7392#64) + 0x15f1#64) .full mid30 ∗
       ptsToU8 ((rb0.sp - 7392#64) + 0x160f#64) .full v31) ⊢
      ptsTo ((rb0.sp - 7392#64) + 0x15f0#64) .full (clampScalarBytes (coinsDraw tape2 32).1) := by
    rintro _ _ rfl rfl; rw [hcl_eq]; exact Entails.of_eq (hsplit_3 _ _).symm
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_left _ (hjoin_cl _ _
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_and]
        match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and]
        match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)))) ?_
  have hcl32 : (clampScalarBytes (coinsDraw tape2 32).1).length = 32 := by rw [hcl_eq]; simp [hl30]
  sep_rw [Entails.of_eq (split32_16_16 ((rb0.sp - 7392#64) + 0x15f0#64) hcl32)]; sym_steps to 0x1154
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_16_16 ((rb0.sp - 7392#64) + 0xfd0#64) hcl32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_16_16 ((rb0.sp - 7392#64) + 0x15f0#64) hcl32).symm)]
  refine reaches_forget_ptsTo_at ((rb0.sp - 7392#64) + 0x15f0#64) 32 (by sep_frame; exact Entails.rfl) hcl32 ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (env.private_key_derive_pub_ok ((rb0.sp - 7392#64) + 0x9b0#64) ((rb0.sp - 7392#64) + 0xfd0#64)
    .full (clampScalarBytes (coinsDraw tape2 32).1))
  have hcsD := ‹CalleeSavedPreserved _ _›
  have hfold_pub : ptsTo ((rb0.sp - 7392#64) + 0x9b0#64) .full (CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes (coinsDraw tape2 32).1)) ⊢
      PublicKeyAt ((rb0.sp - 7392#64) + 0x9b0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).publicKey := by
    have hp1 : (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).publicKey.bytes.toList =
        CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes (coinsDraw tape2 32).1) :=
      congrArg CryptoGames.RFC7748.x25519Pubkey (clampScalar_toList_eq h32)
    dsimp only [PublicKeyAt]; rw [hp1, pure_eq_emp (by omega), emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hfold_pub (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (split32_16_16 ((rb0.sp - 7392#64) + 0xfd0#64) hcl32)]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x116c
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_16_16 ((rb0.sp - 7392#64) + 0x9d0#64) hcl32).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_16_16 ((rb0.sp - 7392#64) + 0xfd0#64) hcl32).symm)]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (env.x25519_static_drop_ok ((rb0.sp - 7392#64) + 0xfd0#64) (clampScalarBytes (coinsDraw tape2 32).1))
  have hcsX := ‹CalleeSavedPreserved _ _›
  have hfold_priv : ptsTo ((rb0.sp - 7392#64) + 0x9d0#64) .full (clampScalarBytes (coinsDraw tape2 32).1) ⊢
      PrivateKeyAt ((rb0.sp - 7392#64) + 0x9d0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey := by
    have hp2 : (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey.bytes.toList =
        clampScalarBytes (coinsDraw tape2 32).1 := clampScalar_toList_eq h32
    dsimp only [PrivateKeyAt]; rw [hp2, pure_eq_emp h9d0_32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hfold_priv (by sep_frame; exact Entails.rfl) ?_
  have h15f0_72 : (ptsToUninit ((rb0.sp - 7392#64) + 0x15f0#64) 32 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x1610#64) 0x670) =
      (ptsToUninit ((rb0.sp - 7392#64) + 0x15f0#64) 72 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x1638#64) 0x648) := by
    have h1 := uninit_seg ((rb0.sp - 7392#64) + 0x15f0#64) [32, 0x670] (N := 0x690)
    have h2 := uninit_seg ((rb0.sp - 7392#64) + 0x15f0#64) [72, 0x648] (N := 0x690)
    dsimp only [UninitSegments] at h1 h2; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2; rw [← h1, h2]
  sep_rw [Entails.of_eq h15f0_72]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x1184; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (env.root_key_create_chain_ok ((rb0.sp - 7392#64) + 0x15f0#64) ((rb0.sp - 7392#64) + 0x8a0#64)
    ((rb0.sp - 7392#64) + 0x3f8#64) ((rb0.sp - 7392#64) + 0x9d0#64) .full .full .full
    rk theirRk (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey pa4 sa4)
  have hcsC := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa5, sa5, hpa5, hsa5⟩; sym_bind_regs rB
  refine reaches_forget_ptsTo_at ((rb0.sp - 7392#64) + 0x8a0#64) 32 (by sep_frame; exact Entails.rfl) hrk32 ?_
  have hm_9f0 := uninit_seg ((rb0.sp - 7392#64) + 0x9f0#64) [0x5e0, 32, 0x600] (N := 0xc00)
  have hfold_kp2 : (PublicKeyAt ((rb0.sp - 7392#64) + 0x9b0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).publicKey ∗
      PrivateKeyAt ((rb0.sp - 7392#64) + 0x9d0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32).privateKey) ⊢
      KeyPairAt ((rb0.sp - 7392#64) + 0x9b0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 h32) := by
    dsimp only [KeyPairAt]; rw [pure_eq_emp h9b0_64, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_kp2 (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by rw [hm_9f0]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hk pa5 sa5 rB hpa5 hsa5 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsD)) hcsX)) hcsC))

set_option maxHeartbeats 400000 in
private theorem bug02_spqr_init_121c_to_12e4 {Rest : SepProp} {rb0 rAfterCp : MachineRegs}
    {rem pa5 sa5 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (pqrKey padSpqr pqState : List (BitVec 8)) (selfS : Bool)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat) (hrem : pops.callStack ≤ rem)
    (hpqr32 : pqrKey.length = 32) (hpadSpqr : padSpqr.length = 4)
    (hspqr_ok : spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = .ok pqState)
    (hpa5 : pops.callPhys ≤ pa5) (hsa5 : pops.callSlots ≤ sa5)
    (hsp : rAfterCp.sp = rb0.sp - 7392#64)
    (hx0 : rAfterCp.x0 = if selfS then 0xffffffff#64 else 25000#64) (hx1 : rAfterCp.x1 = 2000#64)
    (hx19 : rAfterCp.x19 = sretPtr) (hx20 : rAfterCp.x20 = (rb0.sp - 7392#64) + 0x338#64)
    (hx21 : rAfterCp.x21 = (rb0.sp - 7392#64) + 0x378#64) (hx22 : rAfterCp.x22 = (rb0.sp - 7392#64) + 0xfd0#64)
    (hx24 : rAfterCp.x24 = (rb0.sp - 7392#64) + 0x1c30#64) (hx29 : rAfterCp.x29 = (rb0.sp - 7392#64) + 0x1c80#64)
    (hsimd : SimdCsEq rb0 rAfterCp)
    (hk : ∀ pa6 sa6 (r9 : MachineRegs), let spF := rb0.sp - 7392#64
      pa5 - pops.callPhys ≤ pa6 → sa5 - pops.callSlots ≤ sa6 →
      r9.sp = spF → r9.x19 = sretPtr → r9.x20 = spF + 0x338#64 → r9.x21 = spF + 0x378#64 →
      r9.x24 = spF + 0x1c30#64 → r9.x29 = spF + 0x1c80#64 → SimdCsEq rb0 r9 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x12e4#64)
        (ctx ∗ regsOwn r9 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x8e4#64) 0x2c ∗
          ptsToU64 (spF + 0xfd0#64) .full 0#64 ∗ RustVecU8Own m.Block (spF + 0xfd8#64) .full pqState ∗
          ptsToUninit (spF + 0xff0#64) 0xc40 ∗ m.Heap pa6 sa6 ∗ Rest) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x121c#64)
      (ctx ∗ regsOwn rAfterCp ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x8e4#64) 0x0c ∗
        ptsTo (spF + 0x8f0#64) .full pqrKey ∗ ptsToUninit (spF + 0xfd0#64) 32 ∗
        ptsToUninit (spF + 0xff0#64) 0x600 ∗ ptsToUninit (spF + 0x15f0#64) 8 ∗
        ptsToUninit (spF + 0x15f8#64) 8 ∗ ptsToUninit (spF + 0x1600#64) 4 ∗
        ptsToUninit (spF + 0x1604#64) 4 ∗ ptsToUninit (spF + 0x1608#64) 8 ∗
        ptsToUninit (spF + 0x1610#64) 4 ∗ ptsTo (spF + 0x1614#64) .full padSpqr ∗
        ptsToUninit (spF + 0x1618#64) 0x618 ∗ m.Heap pa5 sa5 ∗ Rest) post := by
  intro spF
  have hbnds : spF.toNat % 16 = 0 ∧ (spF + 0x15f0#64).toNat + 40 ≤ 2 ^ 64 ∧
      spF + 0x8f0#64 ≠ 0#64 ∧ (spF + 0x8f0#64).toNat + 32 ≤ 2 ^ 64 ∧
      spF + 0x15f0#64 ≠ 0#64 ∧ (spF + 0x15f0#64).toNat % 8 = 0 ∧
      spF + 0xfd0#64 ≠ 0#64 ∧ (spF + 0xfd0#64).toNat % 8 = 0 ∧ (spF + 0xfd0#64).toNat + 0x20 ≤ 2 ^ 64 := by
    clear hk env hsp hx0 hx1 hx19 hx20 hx21 hx22 hx24 hx29 hsimd; dsimp only [spF]
    exact ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
  rcases hbnds with ⟨hspF_al, h15f0_40, h8f0_ne, h8f0_32, h15f0_ne, h15f0_al, hfd0_ne, hfd0_al, hfd0_32⟩
  have hauth_lt : (initSpqrParams pqrKey selfS).authKey.length ≤ 1024 := by simp [initSpqrParams, hpqr32]
  have hcode := env.hcode; have hv_is := env.hpl.no_veneers bug02InitiateAtom.id 0x125c
  have _ := h15f0_ne; have _ := h15f0_al; have _ := hfd0_ne; have _ := hfd0_al; have _ := hfd0_32; have _ := hauth_lt
  have _ := hcode; have _ := hv_is; have _ := hrem; have _ := hpa5; have _ := hsa5; have _ := hspF_al
  refine reaches_pers_extract (bug02_cst8_off48_u64 env) ?_
  rw [regs_eq_of_fields rAfterCp { rAfterCp with
      sp := spF, x0 := if selfS then 0xffffffff#64 else 25000#64, x1 := 2000#64, x19 := sretPtr,
      x20 := spF + 0x338#64, x21 := spF + 0x378#64, x22 := spF + 0xfd0#64,
      x24 := spF + 0x1c30#64, x29 := spF + 0x1c80#64 }
    (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h24 := hx24) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]; sym_steps to 0x125c
  rw [show BitVec.truncate 32 (if selfS then 0xffffffff#64 else 25000#64) =
      if selfS then 0xffffffff#32 else 25000#32 by cases selfS <;> rfl]
  refine reaches_apply_sub (by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        fold_spqrParamsOwn ((rb0.sp - 7392#64) + 0x15f0#64) ((rb0.sp - 7392#64) + 0x8f0#64) selfS
          h15f0_40 hpadSpqr h8f0_ne hpqr32 h8f0_32) (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (env.spqr_initial_state_ok ((rb0.sp - 7392#64) + 0x15f0#64) ((rb0.sp - 7392#64) + 0x8f0#64)
    ((rb0.sp - 7392#64) + 0xfd0#64) .full .full (initSpqrParams pqrKey selfS) emp pa5 sa5)
  have hcsIs := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa6, sa6, hpa6, hsa6⟩
  rw [hspqr_ok]; dsimp only [SpqrByteVecResultOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_spqrParams selfS hpqr32 (by sep_frame; exact Entails.rfl) ?_
  have hm8e4 := uninit_seg ((rb0.sp - 7392#64) + 0x8e4#64) [0x0c, 32] (N := 0x2c)
  have hmff0 := uninit_seg ((rb0.sp - 7392#64) + 0xff0#64) [0x600, 0x28, 0x618] (N := 0xc40)
  dsimp only [UninitSegments] at hm8e4 hmff0; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm8e4 hmff0
  sep_rw [Entails.of_eq hm8e4.symm]; sep_rw [Entails.of_eq hmff0.symm]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x12e4; sym_bind_regs r9
  exact Reaches.mono_pre (by sep_perm)
    (hk pa6 sa6 r9 hpa6 hsa6 rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsIs)))

end Private

/-! ## 5. Public Stage 3 Theorem (`+0x0b64..+0x12e4`) -/

set_option maxHeartbeats 600000 in
/-- Steps `Bug02`'s mutated `initiate` from `+0x0b64` through `kpk` copy, 32 `coins_fill(4)` draws,
`kyber::encapsulate`, `kem::Ciphertext::serialize`, `HandshakeKeys::derive`, `sendKp`,
`RootKey::create_chain`, `spqr_chain_params`, and `spqr::initial_state` (`Ok(pqState)`),
arriving at `+0x12e4`. -/
theorem bug02_initiate_b64_to_12e4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Keep : SepProp} {rb0 r7 : MachineRegs} {rem pa3 sa3 : Nat}
    {dqTape : Dfrac} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf np1 : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (tape1 : List (BitVec 8))
    (dh1 dh2 dh3 sendRk pqState : List (BitVec 8)) (sendCk : ChainKey)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hterm : Kyber1024EncapsTerminates bundle.kyberPreKeyPublicRaw)
    (hsec_len : (List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3).length = 128)
    (hsec_ne : secBuf ≠ 0#64) (hsec_bnd : secBuf.toNat + 192 ≤ 2 ^ 64)
    (hcc_ok :
      let (_, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
      let (rk, _, _) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
      let sendKp := initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1 (coinsDraw_fst_length (tape1.drop 128) 32)
      pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey = .ok (sendRk, sendCk))
    (hspqr_ok :
      let (_, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
      let (_, _, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
      spqrInitialStateRes F K (initSpqrParams pqrKey selfS) = .ok pqState)
    (hpa3 : 623616 + 2 * pops.callPhys ≤ pa3) (hsa3 : 96 + 2 * pops.callSlots ≤ sa3)
    (hsp : r7.sp = rb0.sp - 7392#64) (hx19 : r7.x19 = sretPtr)
    (hx20 : r7.x20 = (rb0.sp - 7392#64) + 0x338#64) (hx21 : r7.x21 = (rb0.sp - 7392#64) + 0x378#64)
    (hx22 : r7.x22 = (rb0.sp - 7392#64) + 0x3f8#64) (hx23 : r7.x23 = (rb0.sp - 7392#64) + 0x80#64)
    (hx29 : r7.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd : SimdCsEq rb0 r7)
    (hok : ∀ (ctPtr ctLen : BitVec 64) pa6 sa6 (r9 : MachineRegs),
      let spF := rb0.sp - 7392#64
      let (ctBs, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
      let (_, ck, _) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
      let sendKp := initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1 (coinsDraw_fst_length (tape1.drop 128) 32)
      let np2 := np1 + BitVec.ofNat 64 (min tape1.length 128)
      let tape2 := tape1.drop 128
      let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32)
      let tape3 := tape2.drop 32
      ctBs.length = 1568 → sendRk.length = 32 →
      pa3 - (623616 + 2 * pops.callPhys) ≤ pa6 → sa3 - (96 + 2 * pops.callSlots) ≤ sa6 →
      r9.sp = spF → r9.x19 = sretPtr → r9.x20 = spF + 0x338#64 → r9.x21 = spF + 0x378#64 →
      r9.x24 = spF + 0x1c30#64 → r9.x29 = spF + 0x1c80#64 → SimdCsEq rb0 r9 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x12e4#64)
        (ctx ∗ regsOwn r9 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x60 ∗
          ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
          ptsToU64 (spF + 0x70#64) .full (spF + 0x3f8#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
          BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
          Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x2e0 ∗ ChainKeyAt (spF + 0x8c0#64) .full ck ∗
          ptsToUninit (spF + 0x8e4#64) 0x2c ∗ ChainKeyAt (spF + 0x910#64) .full sendCk ∗
          ptsToUninit (spF + 0x934#64) 0x7c ∗ KeyPairAt (spF + 0x9b0#64) .full sendKp ∗
          ptsToUninit (spF + 0x9f0#64) 0x5e0 ∗ ptsToU64 (spF + 0xfd0#64) .full 0#64 ∗
          RustVecU8Own m.Block (spF + 0xfd8#64) .full pqState ∗ ptsToUninit (spF + 0xff0#64) 0xc40 ∗
          ptsTo (spF + 0x1c30#64) .full sendRk ∗ ptsToUninit (spF + 0x1c50#64) 0x30 ∗
          CoinsState pl dqTape np3 tape3 ∗ m.Heap pa6 sa6 ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xb64#64)
      (ctx ∗ regsOwn r7 ∗ StackBelow spF rem ∗
        ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x1670 ∗
        ptsTo (spF + 0x1c50#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
        ptsToU64 (spF + 0x1c60#64) .full 128#64 ∗ ptsToUninit (spF + 0x1c68#64) 0x18 ∗
        ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + 128#64) 64 ∗
        m.Block secBuf 192 ∗ CoinsState pl dqTape np1 tape1 ∗ m.Heap pa3 sa3 ∗ Keep) post := by
  have hcode := env.hcode; have hv_b80 := env.hpl.no_veneers bug02InitiateAtom.id 0xb80
  have hv_cp := env.hpl.no_veneers bug02InitiateAtom.id 0x1218
  have _ := hcode; have _ := hv_b80; have _ := hv_cp; have _ := hx23; intro spF secPrefix
  have h910_36 : (spF + 0x910#64).toNat + 36 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h00_sp : ptsToUninit spF 0x78 =
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x5c ∗ ptsToUninit (spF + 0x64#64) 4 ∗
       ptsToUninit (spF + 0x68#64) 4 ∗ ptsToUninit (spF + 0x6c#64) 4 ∗ ptsToUninit (spF + 0x70#64) 8) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using uninit_seg spF [8, 0x5c, 4, 4, 4, 8]
  have h5e0_sp : ptsToUninit (spF + 0x5e0#64) 0x1670 =
      (ptsToUninit (spF + 0x5e0#64) 0x340 ∗ ptsToUninit (spF + 0x920#64) 100 ∗ ptsToUninit (spF + 0x984#64) 0x2c ∗
       ptsToUninit (spF + 0x9b0#64) 1568 ∗ ptsToUninit (spF + 0xfd0#64) 32 ∗ ptsToUninit (spF + 0xff0#64) 0x600 ∗
       ptsToUninit (spF + 0x15f0#64) 4 ∗ ptsToUninit (spF + 0x15f4#64) 1596 ∗ ptsToUninit (spF + 0x1c30#64) 32) := by
    simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
      uninit_seg (spF + 0x5e0#64) [0x340, 100, 0x2c, 1568, 32, 0x600, 4, 1596, 32]
  sep_rw [Entails.of_eq h00_sp]; sep_rw [Entails.of_eq h5e0_sp]
  refine reaches_apply_sub (params758_kpk_lens m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hkpk_ne, hkpk_bnd⟩; have _ := hkpk_ne
  rw [regs_eq_of_fields r7 { r7 with
      sp := spF, x19 := sretPtr, x20 := spF + 0x338#64, x21 := spF + 0x378#64,
      x22 := spF + 0x3f8#64, x29 := spF + 0x1c80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h29 := hx29) (hsp := hsp)]; dsimp only [spF]
  sym_steps to 0xb80; sym_bind_regs rMc
  have hdst_mc0 : rMc.x0.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by
    dsimp only [rMc]; simp [hkpk_len]; bv_omega
  have hsrc_mc0 : rMc.x1.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by
    dsimp only [rMc]; simp [hkpk_len]; omega
  have hlen_mc0 : bundle.kyberPreKeyPublicRaw.length = (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat := by
    simp [hkpk_len]
  rw [regs_eq_of_fields rMc { rMc with x2 := BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length }
    (h2 := by dsimp only [rMc]; simp [hkpk_len])]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (bug02_memcpy_uninit_ok env .full bundle.kyberPreKeyPublicRaw); have hcsM := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rB84
  refine reaches_apply_sub (sepImp_mp_swap
      (ptsToU64 ((rb0.sp - 7392#64) + 0x418#64) .full kpkClonePtr ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x420#64) .full 1568#64 ∗ ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw)
      (Bug02Params758 m (rb0.sp - 7392#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by dsimp only [spF, ptsToU64]; sep_perm)
    (bug02_coins_all_b84_to_fa8 (rb0 := rb0) (rb := rB84) (rem := rem) (dqTape := dqTape)
      (Keep := ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x64#64) 4 ∗ ptsToUninit (spF + 0x6c#64) 4 ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x3f8#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗ Bug02WakerSlots pl spF ∗
        ptsToUninit (spF + 0x5e0#64) 0x340 ∗ ptsToUninit (spF + 0x920#64) 100 ∗ ptsToUninit (spF + 0x984#64) 0x2c ∗
        ptsTo (spF + 0x9b0#64) .full bundle.kyberPreKeyPublicRaw ∗ ptsToUninit (spF + 0xff0#64) 0x600 ∗
        ptsToUninit (spF + 0x15f4#64) 1596 ∗ ptsToUninit (spF + 0x1c30#64) 32 ∗
        ptsTo (spF + 0x1c50#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ ptsToU64 (spF + 0x1c60#64) .full 128#64 ∗
        ptsToUninit (spF + 0x1c68#64) 0x18 ∗ ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + 128#64) 64 ∗
        m.Block secBuf 192 ∗ m.Heap pa3 sa3 ∗ Keep)
      sretPtr np1 tape1 env hsp0 hf_le (by omega) rfl rfl rfl rfl rfl (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsM)
      fun rFac hF_sp hF_0 hF_1 hF_8 hF_19 hF_20 hF_21 hF_29 hF_simd => ?_)
  have h60_eq : (ptsToUninit (spF + 0x08#64) 0x58 ∗ ptsToUninit (spF + 0x60#64) 8 ∗ ptsToUninit (spF + 0x68#64) 8) =
      (ptsToUninit (spF + 0x08#64) 0x5c ∗ ptsToUninit (spF + 0x64#64) 4 ∗ ptsToUninit (spF + 0x68#64) 4 ∗ ptsToUninit (spF + 0x6c#64) 4) := by
    have a := uninit_seg (spF + 0x08#64) [0x58, 8, 8] (N := 0x68)
    have b := uninit_seg (spF + 0x08#64) [0x5c, 4, 4, 4] (N := 0x68)
    dsimp only [UninitSegments] at a b; simp only [BitVec.add_assoc, BitVec.reduceAdd] at a b; exact a.symm.trans b
  refine reaches_apply_sub (Entails.of_eq h60_eq.symm) (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
  let np2 := np1 + BitVec.ofNat 64 (min tape1.length 128); let tape2 := tape1.drop 128
  let KeepShared := ptsToU64 (spF + 0x70#64) .full (spF + 0x3f8#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
    Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
    Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗ Bug02WakerSlots pl spF ∗
    ptsToUninit (spF + 0x5e0#64) 0x340 ∗ CoinsState pl dqTape np2 tape2 ∗ Keep
  refine Reaches.mono_pre (by dsimp only [spF, KeepShared, np2, tape2]; sep_perm)
    (bug02_encaps_fa8_to_1028 (rb0 := rb0) (rFac := rFac) (rem := rem) (pa3 := pa3) (sa3 := sa3)
      (KeepEnc := ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 0x58 ∗ ptsToUninit (spF + 0x60#64) 8 ∗
        ptsToUninit (spF + 0x68#64) 8 ∗ ptsToUninit (spF + 0x920#64) 100 ∗ ptsToUninit (spF + 0x984#64) 0x2c ∗
        ptsTo (spF + 0x1c50#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗ ptsToU64 (spF + 0x1c60#64) .full 128#64 ∗
        ptsToUninit (spF + 0x1c68#64) 0x18 ∗ ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + 128#64) 64 ∗
        m.Block secBuf 192 ∗ KeepShared)
      sretPtr bundle.kyberPreKeyPublicRaw tape1 env hsp0 hf_le hrem hkpk_len hterm (by omega) (by omega)
      hF_sp hF_0 hF_1 hF_8 hF_19 hF_20 hF_21 hF_29 hF_simd
      fun ctPtr ctLen ctBuf ssBuf pa4 sa4 rSer hct_len hss_len hct_ne hss_ne hss_bnd hpa4 hsa4
          hS_sp hS_0 hS_1 hS_19 hS_20 hS_21 hS_25 hS_26 hS_29 hS_simd => ?_)
  let ctBs := (pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)).1
  let ssBs := (pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)).2
  let dk := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
  let rk := dk.1; let ck := dk.2.1; let pqrKey := dk.2.2
  refine Reaches.mono_pre (by dsimp only [spF, KeepShared]; sep_perm)
    (bug02_post_serialize_1028_to_1098 (rb0 := rb0) (rSer := rSer) (rem := rem) (paS := pa4) (saS := sa4)
      (Rest := BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗ KeepShared)
      sretPtr ctPtr ctLen ctBuf ssBuf secBuf bundle.kyberPreKeyPublicRaw ctBs ssBs dh1 dh2 dh3 env
      hsp0 hf_le (by omega) hkpk_len hct_len hss_len hsec_len hsec_ne hsec_bnd hct_ne hss_ne hss_bnd
      hS_sp hS_0 hS_1 hS_19 hS_20 hS_21 hS_25 hS_26 hS_29 hS_simd
      fun r8 hsp8 h19_8 h20_8 h21_8 h29_8 hsimd8 => ?_)
  refine Reaches.mono_pre (by dsimp only [spF, KeepShared, dk, rk, ck, pqrKey]; sep_perm)
    (bug02_rearrange_keys_1098_to_1110 (rb0 := rb0) (r8 := r8) (rem := rem) (dqTape := dqTape)
      (Rest := ptsToUninit spF 0x60 ∗ ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToU64 (spF + 0x70#64) .full (spF + 0x3f8#64) ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗ Bug02WakerSlots pl spF ∗
        m.Heap pa4 sa4 ∗ Keep)
      sretPtr np2 rk pqrKey tape2 ck env hsp0 hf_le (by omega) hsp8 h19_8 h20_8 h21_8 h29_8 hsimd8
      fun rA hrk32 hpqr32 hspA h19A h20A h21A h25A h29A hsimdA => ?_)
  refine reaches_apply_sub (params758_spk3f8_selfS_lens m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
  let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32); let tape3 := tape2.drop 32
  let RestSend := ptsToUninit spF 0x60 ∗ ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
    ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗ BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
    Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
    ptsToU8 (spF + 0x449#64) .full (if selfS then 1#8 else 0#8) ∗
    ((PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic ∗ ptsToU8 (spF + 0x449#64) .full (if selfS then 1#8 else 0#8)) -∗
      Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) ∗
    Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x2c0 ∗ ChainKeyAt (spF + 0x8c0#64) .full ck ∗
    ptsToUninit (spF + 0x8e4#64) 0x0c ∗ ptsTo (spF + 0x8f0#64) .full pqrKey ∗ CoinsState pl dqTape np3 tape3 ∗ Keep
  refine reaches_mono_pre'
    (bug02_sendkp_and_chain_1110_to_1188 (rb0 := rb0) (rA := rA) (rem := rem) (pa4 := pa4) (sa4 := sa4)
      (Rest := RestSend) sretPtr rk tape2 bundle.signedPreKeyPublic env hsp0 hf_le (by omega) hrk32
      (by omega) (by omega) hspA h19A h20A h21A h25A h29A hsimdA
      fun pa5 sa5 rB hpa5 hsa5 hspB h19B h20B h21B h22B _ h25B h26B h29B hsimdB => ?_)
    (by dsimp only [spF, RestSend, np3, tape3]; sep_perm)
  dsimp only [RestSend]
  have hcc_eq : pops.createChainEval rk bundle.signedPreKeyPublic
      (initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)).privateKey =
      .ok (sendRk, sendCk) := hcc_ok
  rw [hcc_eq]; dsimp only [CreateChainResultOwn]; sym_open_inv as ⟨_, hsrk32⟩
  obtain ⟨w0, w28, ck0, x20, q4, ck4, qTail, hsrc_cc, hdst_srk, hdst_sck⟩ :=
    split_createChain_ok (spF + 0x15f0#64) (spF + 0x1c30#64) (spF + 0x910#64) sendCk hsrk32 h910_36
  refine reaches_apply_sub hsrc_cc (by dsimp only [spF]; sep_frame; exact Entails.rfl) ?_
  have hsp_cc : (ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x2c0 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x8a0#64) 32 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0x910#64) 0xa0 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x9f0#64) 0xc00 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0x1638#64) 0x648) ⊢
      ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x2e0 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x910#64) 4 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0x914#64) 16 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x924#64) 16 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0x934#64) 0x7c ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x9f0#64) 0x5e0 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0xfd0#64) 32 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0xff0#64) 0x600 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0x1638#64) 0x5f8 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x1c30#64) 4 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0x1c34#64) 16 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x1c44#64) 8 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0x1c4c#64) 4 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x1c50#64) 0x30 := by
    have s1 := uninit_seg ((rb0.sp - 7392#64) + 0x5e0#64) [0x2c0, 32] (N := 0x2e0)
    have s2 := uninit_seg ((rb0.sp - 7392#64) + 0x910#64) [4, 16, 16, 0x7c] (N := 0xa0)
    have s3 := uninit_seg ((rb0.sp - 7392#64) + 0x9f0#64) [0x5e0, 32, 0x600] (N := 0xc00)
    have s4 := uninit_seg ((rb0.sp - 7392#64) + 0x1638#64) [0x5f8, 4, 16, 8, 4, 0x30] (N := 0x648)
    rw [s1, s2, s3, s4]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_apply_sub hsp_cc (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields rB { rB with
      sp := spF, x19 := sretPtr, x20 := spF + 0x338#64, x21 := spF + 0x378#64, x22 := spF + 0xfd0#64,
      x25 := spF + 0x8a0#64, x26 := spF + 0x15f0#64, x29 := spF + 0x1c80#64 }
    (h19 := h19B) (h20 := h20B) (h21 := h21B) (h22 := h22B) (h25 := h25B) (h26 := h26B) (h29 := h29B) (hsp := hspB)]
  dsimp only [spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x1218; sym_bind_regs rCp
  rw [pack64_lo32 w28 ck0, pack64_hi32 w28 ck0]; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst_srk hdst_sck
  refine reaches_apply_sub hdst_srk (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub hdst_sck (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (sepImp_mp_swap
          (PublicKeyAt ((rb0.sp - 7392#64) + 0x3f8#64) .full bundle.signedPreKeyPublic ∗
           ptsToU8 ((rb0.sp - 7392#64) + 0x449#64) .full (if selfS then 1#8 else 0#8))
          (Bug02Params758 m (rb0.sp - 7392#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
        (by sep_frame; exact Entails.rfl)
        (reaches_forget_u32 ((rb0.sp - 7392#64) + 0x15f0#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_u32 ((rb0.sp - 7392#64) + 0x15f4#64) _ (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_at ((rb0.sp - 7392#64) + 0x15f8#64) 16 (by dsimp only [AtomSep.ptsToU128]; sep_frame; exact Entails.rfl) rfl
              (reaches_forget_u64 ((rb0.sp - 7392#64) + 0x1608#64) _ (by sep_frame; exact Entails.rfl)
                (reaches_forget_u64 ((rb0.sp - 7392#64) + 0x1610#64) _ (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_at ((rb0.sp - 7392#64) + 0x1618#64) 16 (by sep_frame; exact Entails.rfl) rfl
                    (reaches_forget_ptsTo_at ((rb0.sp - 7392#64) + 0x1628#64) 16 (by sep_frame; exact Entails.rfl) rfl ?_)))))))))
  have hm15f0 : (ptsToUninit ((rb0.sp - 7392#64) + 0x15f0#64) 4 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x15f4#64) 4 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0x15f8#64) 16 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x1608#64) 8 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0x1610#64) 8 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x1618#64) 16 ∗
      ptsToUninit ((rb0.sp - 7392#64) + 0x1628#64) 16 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x1638#64) 0x5f8) =
      (ptsToUninit ((rb0.sp - 7392#64) + 0x15f0#64) 8 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x15f8#64) 8 ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x1600#64) 4 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x1604#64) 4 ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x1608#64) 8 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x1610#64) 4 ∗
       ptsToUninit ((rb0.sp - 7392#64) + 0x1614#64) 4 ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x1618#64) 0x618) := by
    have a := uninit_seg ((rb0.sp - 7392#64) + 0x15f0#64) [4, 4, 16, 8, 8, 16, 16, 0x5f8] (N := 0x640)
    have b := uninit_seg ((rb0.sp - 7392#64) + 0x15f0#64) [8, 8, 4, 4, 8, 4, 4, 0x618] (N := 0x640)
    dsimp only [UninitSegments] at a b; simp only [BitVec.add_assoc, BitVec.reduceAdd] at a b; exact a.symm.trans b
  refine reaches_apply_sub (Entails.of_eq hm15f0) (by sep_frame; exact Entails.rfl)
    (reaches_materialize_uninit ((rb0.sp - 7392#64) + 0x1614#64) 4 (by sep_frame; exact Entails.rfl) fun padSpqr hpadSpqr => ?_)
  have hx0_cp : (BitVec.zeroExtend 32 (if selfS = true then 1#8 else 0#8) != 0#32) = selfS := by cases selfS <;> decide
  have _ := hx0_cp; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (env.spqr_chain_params_ok selfS); have hcsCp := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hx0_ret, hx1_ret⟩; sym_bind_regs rAfterCp
  exact Reaches.mono_pre (by sep_perm)
    (bug02_spqr_init_121c_to_12e4 (rb0 := rb0) (rAfterCp := rAfterCp) (rem := rem) (pa5 := pa5) (sa5 := sa5)
      (Rest := ptsToUninit (rb0.sp - 7392#64) 0x60 ∗ ptsToU64 ((rb0.sp - 7392#64) + 0x60#64) .full ctPtr ∗
        ptsToU64 ((rb0.sp - 7392#64) + 0x68#64) .full ctLen ∗
        ptsToU64 ((rb0.sp - 7392#64) + 0x70#64) .full ((rb0.sp - 7392#64) + 0x3f8#64) ∗
        ptsToU64 ((rb0.sp - 7392#64) + 0x78#64) .full ((rb0.sp - 7392#64) + 0x3b8#64) ∗
        BoxSliceRegsOwn m.Block ctPtr ctLen (8#8 :: ctBs) ∗
        Bug02InitiateLocals pl (rb0.sp - 7392#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
        Bug02Params758 m (rb0.sp - 7392#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        Bug02WakerSlots pl (rb0.sp - 7392#64) ∗ ptsToUninit ((rb0.sp - 7392#64) + 0x5e0#64) 0x2e0 ∗
        ChainKeyAt ((rb0.sp - 7392#64) + 0x8c0#64) .full ck ∗ ChainKeyAt ((rb0.sp - 7392#64) + 0x910#64) .full sendCk ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x934#64) 0x7c ∗
        KeyPairAt ((rb0.sp - 7392#64) + 0x9b0#64) .full (initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)) ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x9f0#64) 0x5e0 ∗ ptsTo ((rb0.sp - 7392#64) + 0x1c30#64) .full sendRk ∗
        ptsToUninit ((rb0.sp - 7392#64) + 0x1c50#64) 0x30 ∗ CoinsState pl dqTape np3 tape3 ∗ Keep)
      sretPtr pqrKey padSpqr pqState selfS env hsp0 hf_le (by omega) hpqr32 hpadSpqr hspqr_ok (by omega) (by omega)
      rfl hx0_ret hx1_ret rfl rfl rfl rfl
      (by change rCp.x24 = _; dsimp only [rCp]; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl) rfl
      (simdCsEq_of_cs (simdCsEq_v8_15 hsimdB) hcsCp)
      fun pa6 sa6 r9 hpa6 hsa6 hsp9 h19_9 h20_9 h21_9 h24_9 h29_9 hsimd9 =>
        Reaches.mono_pre (by dsimp only [spF, dk, ck, ctBs, np2, tape2, np3, tape3]; sep_perm)
          (hok ctPtr ctLen pa6 sa6 r9 hct_len hsrk32 (by omega) (by omega) hsp9 h19_9 h20_9 h21_9 h24_9 h29_9 hsimd9))

end BugInjection.Proofs.Computational.Bug02.Initiate3
