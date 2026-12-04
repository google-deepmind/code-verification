/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` Step 3a: 32 `coins_fill(4)` Draws & `serialize` Borrow (`Cli.HandshakeInitiate2b3a`)

Proves `coins4StepSpec` (`hrm_coins4_step_ok`), the 32 `next_u32` (`signal_session_coins_fill(_, 4)`)
draws and byte-packer forming `initKemCoins` (`+0x0b88..+0x0fac`), `params75c_kpk_lens`, and
borrowed `kem::Ciphertext::serialize` (`kem_ct_serialize_borrowed_ok`) for
`libsignal_cli_handshake::initiate` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Qp Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk CodeAtomLoaded StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepExists sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepImp sepImp_intro pure_sepConj_elim_left ptsTo_append ptsToUninit_add ptsTo_halve ptsTo_agree)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustBoxSliceOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length coinsFillSym)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeyBundleData)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (kemCiphertextSerializeSym BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (kemCiphertextSerializeSpec_frameX16 kemCiphertextSerializeSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom hrm_ctx_initiate)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_v8_15 pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (initKemCoins hrm_coins_fill_uninit_drop_ok)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (regs_eq_of_fields simdCsEq_of_cs reaches_clean_ctx)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2a (drop_min_length_eq InitiateParams75c)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2a (mk_lens)

attribute [local simp] kemCiphertextSerializeSpec_frameX16 kemCiphertextSerializeSpec_frameX30
@[local simp] private theorem readSlice_leBytes32_pair (a b : BitVec 32) : Carbon.Pure.readSlice (leBytes32 a ++ leBytes32 b) 0 8 = leBytes32 a ++ leBytes32 b := rfl
@[local simp] private theorem word32_leBytes32_pair_0 (a b : BitVec 32) : word32OfBytesLE (leBytes32 a ++ leBytes32 b) 0 = a := by simp
@[local simp] private theorem word32_leBytes32_pair_4 (a b : BitVec 32) : word32OfBytesLE (leBytes32 a ++ leBytes32 b) 4 = b := by simp
@[local simp] private theorem trunc8_zext64_32 (w : BitVec 32) : (w.zeroExtend 64).truncate 8 = w.truncate 8 := by ext i hi; simp [BitVec.truncate]

/-! ## 1. `coins_fill(4)` Step Spec, 32-Byte Packer, & Borrowed `Ciphertext::serialize` -/

@[expose] def drawWord (tape1 : List (BitVec 8)) (k : Nat) : BitVec 32 := word32OfBytesLE (coinsDraw (tape1.drop (4 * k)) 4).1 0
@[expose] def npAfter (np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat) : BitVec 64 := np1 + BitVec.ofNat 64 (min tape1.length (4 * k))

private theorem ptsTo_coinsDraw4 (p : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat) :
    ptsTo p .full (coinsDraw (tape1.drop (4 * k)) 4).1 = ptsToU32 p .full (drawWord tape1 k) := by
  dsimp only [ptsToU32, drawWord]
  rw [Carbon.Pure.leBytes32_word32OfBytesLE (xs := (coinsDraw (tape1.drop (4 * k)) 4).1) (off := 0) (by simp [coinsDraw_fst_length]),
    List.drop_zero, List.take_of_length_le (by simp [coinsDraw_fst_length])]

private theorem coinsState_step4 (pl : LinkPlacement) (dqTape : Dfrac) (np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat) :
    CoinsState pl dqTape (npAfter np1 tape1 k + BitVec.ofNat 64 (min (tape1.drop (4 * k)).length 4))
        ((tape1.drop (4 * k)).drop (min (tape1.drop (4 * k)).length 4)) =
      CoinsState pl dqTape (npAfter np1 tape1 (k + 1)) (tape1.drop (4 * (k + 1))) := by
  rw [drop_min_length_eq, List.drop_drop, show 4 * k + 4 = 4 * (k + 1) by omega]
  have hmin : min tape1.length (4 * k) + min (tape1.drop (4 * k)).length 4 = min tape1.length (4 * (k + 1)) := by simp [List.length_drop]; omega
  have hnp : npAfter np1 tape1 k + BitVec.ofNat 64 (min (tape1.drop (4 * k)).length 4) = npAfter np1 tape1 (k + 1) := by dsimp only [npAfter]; rw [← hmin]; bv_omega
  rw [hnp]

@[expose] def coins4StepSpec (pl : LinkPlacement) (dqTape : Dfrac) (dstPtr np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat) : AbiSpec where
  stackNeed := 80
  pre := fun rb => ⌜rb.x0 = dstPtr ∧ rb.x1 = 4#64 ∧ dstPtr.toNat + 4 ≤ 2 ^ 64⌝ ∗ ptsToU32 dstPtr .full 0#32 ∗ CoinsState pl dqTape (npAfter np1 tape1 k) (tape1.drop (4 * k))
  post := fun _ _ => ptsToU32 dstPtr .full (drawWord tape1 k) ∗ CoinsState pl dqTape (npAfter np1 tape1 (k + 1)) (tape1.drop (4 * (k + 1)))

@[local simp] private theorem coins4StepSpec_frameX16 (pl : LinkPlacement) (dqTape : Dfrac) (dstPtr np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat) :
    (coins4StepSpec pl dqTape dstPtr np1 tape1 k).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] private theorem coins4StepSpec_frameX30 (pl : LinkPlacement) (dqTape : Dfrac) (dstPtr np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat) :
    (coins4StepSpec pl dqTape dstPtr np1 tape1 k).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem hrm_coins4_step_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqTape : Dfrac) (dstPtr np1 : BitVec 64) (tape1 : List (BitVec 8)) (k : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr coinsFillSym) ctx (coins4StepSpec pl dqTape dstPtr np1 tape1 k) := by
  have hraw := hrm_coins_fill_uninit_drop_ok (onExit := onExit) dqTape dstPtr (npAfter np1 tape1 k) 4 (tape1.drop (4 * k)) hpl hctx
  intro rb cap hsp hcap; dsimp only [coins4StepSpec]; sym_open_inv as ⟨h0, h1, hb⟩
  refine reaches_forget_ptsTo_len (bs := leBytes32 0#32) dstPtr 4 rfl (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  have h1' : rb.x1.toNat = 4 := by rw [h1]; rfl
  refine Reaches.mono_pre (by dsimp only [HandshakeInitiate0.coinsFillUninitDropSpec]; rw [pure_eq_emp ⟨h0, h1', hb⟩, emp_sepConj]; sep_perm)
    (Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
        dsimp only [HandshakeInitiate0.coinsFillUninitDropSpec]; rw [ptsTo_coinsDraw4, coinsState_step4]; exact Entails.rfl)))))
      (hraw rb cap hsp hcap))

private theorem drawWord_trunc8 (tape1 : List (BitVec 8)) (i : Nat) :
    (drawWord tape1 i).truncate 8 = (coinsDraw (tape1.drop (4 * i)) 4).1.getD 0 0#8 := by
  dsimp only [drawWord]
  have hd : (coinsDraw (tape1.drop (4 * i)) 4).1.length = 4 := coinsDraw_fst_length _ 4
  rcases hcs : (coinsDraw (tape1.drop (4 * i)) 4).1 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
    <;> try (exfalso; rw [hcs] at hd; simp at hd; done)
  have hle := Carbon.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp)
  rw [List.drop_zero] at hle
  have hhead := congrArg List.head? hle
  unfold leBytes32 at hhead
  simp only [List.take_succ_cons, List.head?_cons, Option.some.injEq] at hhead
  simpa using BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hhead)

private theorem ptsToU32_pair_eq (addr : BitVec 64) (w0 w1 : BitVec 32) :
    (ptsToU32 addr .full w0 ∗ ptsToU32 (addr + 4#64) .full w1) =
      ptsTo addr .full (leBytes32 w0 ++ leBytes32 w1) :=
  (ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes32 w0) (bs2 := leBytes32 w1) (by simp [leBytes32])).symm

private theorem join_ptsToU8_8 (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (ptsToU8 p .full b0 ∗ ptsToU8 (p + 1#64) .full b1 ∗ ptsToU8 (p + 2#64) .full b2 ∗
      ptsToU8 (p + 3#64) .full b3 ∗ ptsToU8 (p + 4#64) .full b4 ∗ ptsToU8 (p + 5#64) .full b5 ∗
      ptsToU8 (p + 6#64) .full b6 ∗ ptsToU8 (p + 7#64) .full b7) =
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6, b7] := by
  dsimp only [ptsToU8]
  have s7 := (ptsTo_append (addr := p + 6#64) (dq := .full) (bs1 := [b6]) (bs2 := [b7]) (by simp)).symm
  have s6 := (ptsTo_append (addr := p + 5#64) (dq := .full) (bs1 := [b5]) (bs2 := [b6, b7]) (by simp)).symm
  have s5 := (ptsTo_append (addr := p + 4#64) (dq := .full) (bs1 := [b4]) (bs2 := [b5, b6, b7]) (by simp)).symm
  have s4 := (ptsTo_append (addr := p + 3#64) (dq := .full) (bs1 := [b3]) (bs2 := [b4, b5, b6, b7]) (by simp)).symm
  have s3 := (ptsTo_append (addr := p + 2#64) (dq := .full) (bs1 := [b2]) (bs2 := [b3, b4, b5, b6, b7]) (by simp)).symm
  have s2 := (ptsTo_append (addr := p + 1#64) (dq := .full) (bs1 := [b1]) (bs2 := [b2, b3, b4, b5, b6, b7]) (by simp)).symm
  have s1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := [b0]) (bs2 := [b1, b2, b3, b4, b5, b6, b7]) (by simp)).symm
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, List.cons_append, List.nil_append] at s7 s6 s5 s4 s3 s2 s1
  rw [s7, s6, s5, s4, s3, s2, s1]

private theorem join_kem_coins_32 (p : BitVec 64) (tape1 : List (BitVec 8)) :
    (ptsToU8 p .full ((drawWord tape1 0).truncate 8) ∗ ptsToU8 (p + 1#64) .full ((drawWord tape1 1).truncate 8) ∗ ptsToU8 (p + 2#64) .full ((drawWord tape1 2).truncate 8) ∗ ptsToU8 (p + 3#64) .full ((drawWord tape1 3).truncate 8) ∗
      ptsToU8 (p + 4#64) .full ((drawWord tape1 4).truncate 8) ∗ ptsToU8 (p + 5#64) .full ((drawWord tape1 5).truncate 8) ∗ ptsToU8 (p + 6#64) .full ((drawWord tape1 6).truncate 8) ∗ ptsToU8 (p + 7#64) .full ((drawWord tape1 7).truncate 8) ∗
      ptsToU8 (p + 8#64) .full ((drawWord tape1 8).truncate 8) ∗ ptsToU8 (p + 9#64) .full ((drawWord tape1 9).truncate 8) ∗ ptsToU8 (p + 10#64) .full ((drawWord tape1 10).truncate 8) ∗ ptsToU8 (p + 11#64) .full ((drawWord tape1 11).truncate 8) ∗
      ptsToU8 (p + 12#64) .full ((drawWord tape1 12).truncate 8) ∗ ptsToU8 (p + 13#64) .full ((drawWord tape1 13).truncate 8) ∗ ptsToU8 (p + 14#64) .full ((drawWord tape1 14).truncate 8) ∗ ptsToU8 (p + 15#64) .full ((drawWord tape1 15).truncate 8) ∗
      ptsToU8 (p + 16#64) .full ((drawWord tape1 16).truncate 8) ∗ ptsToU8 (p + 17#64) .full ((drawWord tape1 17).truncate 8) ∗ ptsToU8 (p + 18#64) .full ((drawWord tape1 18).truncate 8) ∗ ptsToU8 (p + 19#64) .full ((drawWord tape1 19).truncate 8) ∗
      ptsToU8 (p + 20#64) .full ((drawWord tape1 20).truncate 8) ∗ ptsToU8 (p + 21#64) .full ((drawWord tape1 21).truncate 8) ∗ ptsToU8 (p + 22#64) .full ((drawWord tape1 22).truncate 8) ∗ ptsToU8 (p + 23#64) .full ((drawWord tape1 23).truncate 8) ∗
      ptsToU8 (p + 24#64) .full ((drawWord tape1 24).truncate 8) ∗ ptsToU8 (p + 25#64) .full ((drawWord tape1 25).truncate 8) ∗ ptsToU8 (p + 26#64) .full ((drawWord tape1 26).truncate 8) ∗ ptsToU8 (p + 27#64) .full ((drawWord tape1 27).truncate 8) ∗
      ptsToU8 (p + 28#64) .full ((drawWord tape1 28).truncate 8) ∗ ptsToU8 (p + 29#64) .full ((drawWord tape1 29).truncate 8) ∗ ptsToU8 (p + 30#64) .full ((drawWord tape1 30).truncate 8) ∗ ptsToU8 (p + 31#64) .full ((drawWord tape1 31).truncate 8)) ⊢
    ptsTo p .full (initKemCoins tape1) := by
  have g0 := join_ptsToU8_8 p ((drawWord tape1 0).truncate 8) ((drawWord tape1 1).truncate 8) ((drawWord tape1 2).truncate 8) ((drawWord tape1 3).truncate 8) ((drawWord tape1 4).truncate 8) ((drawWord tape1 5).truncate 8) ((drawWord tape1 6).truncate 8) ((drawWord tape1 7).truncate 8)
  have g1 := join_ptsToU8_8 (p + 8#64) ((drawWord tape1 8).truncate 8) ((drawWord tape1 9).truncate 8) ((drawWord tape1 10).truncate 8) ((drawWord tape1 11).truncate 8) ((drawWord tape1 12).truncate 8) ((drawWord tape1 13).truncate 8) ((drawWord tape1 14).truncate 8) ((drawWord tape1 15).truncate 8)
  have g2 := join_ptsToU8_8 (p + 16#64) ((drawWord tape1 16).truncate 8) ((drawWord tape1 17).truncate 8) ((drawWord tape1 18).truncate 8) ((drawWord tape1 19).truncate 8) ((drawWord tape1 20).truncate 8) ((drawWord tape1 21).truncate 8) ((drawWord tape1 22).truncate 8) ((drawWord tape1 23).truncate 8)
  have g3 := join_ptsToU8_8 (p + 24#64) ((drawWord tape1 24).truncate 8) ((drawWord tape1 25).truncate 8) ((drawWord tape1 26).truncate 8) ((drawWord tape1 27).truncate 8) ((drawWord tape1 28).truncate 8) ((drawWord tape1 29).truncate 8) ((drawWord tape1 30).truncate 8) ((drawWord tape1 31).truncate 8)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at g1 g2 g3
  let l0 := [((drawWord tape1 0).truncate 8), ((drawWord tape1 1).truncate 8), ((drawWord tape1 2).truncate 8), ((drawWord tape1 3).truncate 8), ((drawWord tape1 4).truncate 8), ((drawWord tape1 5).truncate 8), ((drawWord tape1 6).truncate 8), ((drawWord tape1 7).truncate 8)]
  let l1 := [((drawWord tape1 8).truncate 8), ((drawWord tape1 9).truncate 8), ((drawWord tape1 10).truncate 8), ((drawWord tape1 11).truncate 8), ((drawWord tape1 12).truncate 8), ((drawWord tape1 13).truncate 8), ((drawWord tape1 14).truncate 8), ((drawWord tape1 15).truncate 8)]
  let l2 := [((drawWord tape1 16).truncate 8), ((drawWord tape1 17).truncate 8), ((drawWord tape1 18).truncate 8), ((drawWord tape1 19).truncate 8), ((drawWord tape1 20).truncate 8), ((drawWord tape1 21).truncate 8), ((drawWord tape1 22).truncate 8), ((drawWord tape1 23).truncate 8)]
  let l3 := [((drawWord tape1 24).truncate 8), ((drawWord tape1 25).truncate 8), ((drawWord tape1 26).truncate 8), ((drawWord tape1 27).truncate 8), ((drawWord tape1 28).truncate 8), ((drawWord tape1 29).truncate 8), ((drawWord tape1 30).truncate 8), ((drawWord tape1 31).truncate 8)]
  have hgroup : (ptsTo p .full l0 ∗ ptsTo (p + 8#64) .full l1 ∗ ptsTo (p + 16#64) .full l2 ∗ ptsTo (p + 24#64) .full l3) =
      ptsTo p .full (initKemCoins tape1) := by
    have a3 := (ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := l2) (bs2 := l3) (by simp [l2, l3])).symm
    have a2 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := l1) (bs2 := l2 ++ l3) (by simp [l1, l2, l3])).symm
    have a1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := l0) (bs2 := l1 ++ (l2 ++ l3)) (by simp [l0, l1, l2, l3])).symm
    simp only [l0, l1, l2, l3, List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, List.cons_append, List.nil_append] at a3 a2 a1 ⊢
    rw [a3, a2, a1]
    have hlist : [((drawWord tape1 0).truncate 8), ((drawWord tape1 1).truncate 8), ((drawWord tape1 2).truncate 8), ((drawWord tape1 3).truncate 8),
        ((drawWord tape1 4).truncate 8), ((drawWord tape1 5).truncate 8), ((drawWord tape1 6).truncate 8), ((drawWord tape1 7).truncate 8),
        ((drawWord tape1 8).truncate 8), ((drawWord tape1 9).truncate 8), ((drawWord tape1 10).truncate 8), ((drawWord tape1 11).truncate 8),
        ((drawWord tape1 12).truncate 8), ((drawWord tape1 13).truncate 8), ((drawWord tape1 14).truncate 8), ((drawWord tape1 15).truncate 8),
        ((drawWord tape1 16).truncate 8), ((drawWord tape1 17).truncate 8), ((drawWord tape1 18).truncate 8), ((drawWord tape1 19).truncate 8),
        ((drawWord tape1 20).truncate 8), ((drawWord tape1 21).truncate 8), ((drawWord tape1 22).truncate 8), ((drawWord tape1 23).truncate 8),
        ((drawWord tape1 24).truncate 8), ((drawWord tape1 25).truncate 8), ((drawWord tape1 26).truncate 8), ((drawWord tape1 27).truncate 8),
        ((drawWord tape1 28).truncate 8), ((drawWord tape1 29).truncate 8), ((drawWord tape1 30).truncate 8), ((drawWord tape1 31).truncate 8)] =
      initKemCoins tape1 := by
      simp only [drawWord_trunc8]
      have hr : List.range 32 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by decide
      unfold initKemCoins; rw [hr]; rfl
    rw [hlist]
  dsimp only [l0, l1, l2, l3] at hgroup
  rw [← hgroup, ← g0, ← g1, ← g2, ← g3]; sep_perm

theorem params75c_kpk_lens {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
      (ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗
        ptsToU64 (spF + 0x430#64) .full 1568#64 ∗
        ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw) ∗
      ((ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗
        ptsToU64 (spF + 0x430#64) .full 1568#64 ∗
        ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw) -∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  dsimp only [InitiateParams75c]; refine pure_sepConj_elim_left fun hp => ?_
  rw [pure_eq_emp hp]; simp only [emp_sepConj]
  refine mk_lens (by sep_frame; exact Entails.rfl) ?_; sep_perm

@[expose] def kemCtSerializeBorrowSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (selfPtr bufPtr : BitVec 64) (ct : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ ct.length = 1568 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + 1568 ≤ 2 ^ 64 ∧
      mallocPhysCost 1569 ≤ physAvail ∧ mallocSlotsCost 1569 ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full bufPtr ∗ ptsToU64 (selfPtr + 8#64) .full 1568#64 ∗
    ptsTo bufPtr .full ct ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    ptsToU64 selfPtr .full bufPtr ∗ ptsToU64 (selfPtr + 8#64) .full 1568#64 ∗
    ptsTo bufPtr .full ct ∗
    BoxSliceRegsOwn m.Block rb'.x0 rb'.x1 (8#8 :: ct) ∗
    m.Heap (physAvail - mallocPhysCost 1569) (slotsAvail - mallocSlotsCost 1569)

theorem kemCtSerializeBorrowSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (selfPtr bufPtr : BitVec 64)
    (ct : List (BitVec 8)) (pa sa : Nat) :
    (kemCtSerializeBorrowSpec m selfPtr bufPtr ct pa sa).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem kemCtSerializeBorrowSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (selfPtr bufPtr : BitVec 64)
    (ct : List (BitVec 8)) (pa sa : Nat) :
    (kemCtSerializeBorrowSpec m selfPtr bufPtr ct pa sa).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

attribute [local simp] kemCtSerializeBorrowSpec_frameX16 kemCtSerializeBorrowSpec_frameX30

theorem kem_ct_serialize_borrowed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortP : SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (selfPtr bufPtr : BitVec 64) {ct : List (BitVec 8)} (hlen : ct.length = 1568) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr kemCiphertextSerializeSym) ctx
      (kemCtSerializeBorrowSpec m selfPtr bufPtr ct pa sa) := by
  let qh : Qp := Qp.full.div2
  have hnot_full : ¬ (Dfrac.own qh = Dfrac.full) := by
    intro h
    have hv := congrArg (fun d => match d with | .own q => q.val | .discarded => 0) h
    dsimp only [qh, Dfrac.full, Qp.div2, Qp.full] at hv; grind
  let Rhalf : SepProp :=
    (ptsTo selfPtr (.own qh) (leBytes64 bufPtr) ∗
      ptsTo (selfPtr + 8#64) (.own qh) (leBytes64 1568#64) ∗
      ptsTo bufPtr (.own qh) ct)
  refine AbiCallOk.conseq
    (spec := (ExtDepsProtocol1.kemCiphertextSerializeSpec m selfPtr (.own qh) ct pa sa).frame Rhalf)
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
    (AbiCallOk.frame Rhalf (hproto.kem_ct_serialize_ok selfPtr (.own qh) ct pa sa))
  · dsimp only [kemCtSerializeBorrowSpec, AbiSpec.frame, ExtDepsProtocol1.kemCiphertextSerializeSpec, Rhalf, ptsToU64]
    refine pure_sepConj_elim_left fun ⟨hx0, _, hs16, hne, hbnd, hpa, hsa⟩ => ?_
    rw [ptsTo_halve selfPtr Qp.full (leBytes64 bufPtr),
      ptsTo_halve (selfPtr + 8#64) Qp.full (leBytes64 1568#64),
      ptsTo_halve bufPtr Qp.full ct]
    have hbox : (ptsTo selfPtr (.own qh) (leBytes64 bufPtr) ∗
        ptsTo (selfPtr + 8#64) (.own qh) (leBytes64 1568#64) ∗
        ptsTo bufPtr (.own qh) ct) ⊢ RustBoxSliceOwn m.Block selfPtr (.own qh) ct := by
      dsimp only [RustBoxSliceOwn, ptsToU64]
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      rw [pure_eq_emp ⟨hs16, by omega, hne, by omega⟩, emp_sepConj]
      simp only [hlen, show (1568 = 0) = False by decide, eq_false hnot_full, ↓reduceIte, sepConj_emp]
      sep_perm
    rw [pure_eq_emp ⟨hx0, hlen, hpa, hsa⟩, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_left _ hbox)); sep_perm
  · dsimp only [kemCtSerializeBorrowSpec, AbiSpec.frame, ExtDepsProtocol1.kemCiphertextSerializeSpec,
      RustBoxSliceOwn, Rhalf, ptsToU64]
    rw [sepExists_sepConj_left, sepExists_sepConj_left]
    refine sepExists_elim fun b' => ?_
    simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    simp only [hlen, show (1568 = 0) = False by decide, eq_false hnot_full, ↓reduceIte, sepConj_emp]
    have hag : (ptsTo selfPtr (.own qh) (leBytes64 b') ∗ ptsTo selfPtr (.own qh) (leBytes64 bufPtr)) ⊢
        ⌜leBytes64 b' = leBytes64 bufPtr⌝ ∗
        ptsTo selfPtr (.own qh) (leBytes64 b') ∗ ptsTo selfPtr (.own qh) (leBytes64 bufPtr) :=
      Carbon.extract_pers (ptsTo_agree rfl)
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsTo selfPtr (.own qh) (leBytes64 b') ∗ ptsTo selfPtr (.own qh) (leBytes64 bufPtr)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hag) ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hle_eq => ?_
    have hb_eq : b' = bufPtr := by
      simpa using congrArg (fun bs => word64OfBytesLE bs 0) hle_eq
    subst hb_eq
    rw [ptsTo_halve selfPtr Qp.full (leBytes64 b'),
      ptsTo_halve (selfPtr + 8#64) Qp.full (leBytes64 1568#64),
      ptsTo_halve b' Qp.full ct]
    sep_perm

/-! ## 2. 32 `coins_fill(4)` Draws & `initKemCoins` Packing (`+0x0b88..+0x0fac`) -/

private theorem uninit_32_16 (p : BitVec 64) : ptsToUninit p 32 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16) := ptsToUninit_add (m := 16) (n := 16) (by decide)
private theorem uninit_16_8 (p : BitVec 64) : ptsToUninit p 16 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8) := ptsToUninit_add (m := 8) (n := 8) (by decide)
private theorem uninit_8_4 (p : BitVec 64) : ptsToUninit p 8 = (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 4) := ptsToUninit_add (m := 4) (n := 4) (by decide)
private theorem uninit_4_2 (p : BitVec 64) : ptsToUninit p 4 = (ptsToUninit p 2 ∗ ptsToUninit (p + 2#64) 2) := ptsToUninit_add (m := 2) (n := 2) (by decide)
private theorem uninit_2_1 (p : BitVec 64) : ptsToUninit p 2 = (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 1) := ptsToUninit_add (m := 1) (n := 1) (by decide)

private def CoinsFrameEq (r0 r : MachineRegs) : Prop :=
  r.x19 = r0.x19 ∧ r.x20 = r0.x20 ∧ r.x21 = r0.x21 ∧ r.x29 = r0.x29
private theorem coinsFrameEq_trans {a b c : MachineRegs} (h1 : CoinsFrameEq a b) (h2 : CoinsFrameEq b c) :
    CoinsFrameEq a c := ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

set_option maxHeartbeats 400000 in
private theorem initiate_coins_0_to_3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (np1 : BitVec 64) (tape1 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem) (hsp : rb.sp = rb0.sp - 7408#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r4 : MachineRegs, let spF := rb0.sp - 7408#64
      r4.sp = spF → CoinsFrameEq rb r4 → SimdCsEq rb0 r4 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xbf0#64)
        (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x68#64) .full (drawWord tape1 0) ∗
          ptsToU32 (spF + 0x60#64) .full (drawWord tape1 1) ∗ ptsToU32 (spF + 0x5c#64) .full (drawWord tape1 2) ∗
          ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 3) ∗ CoinsState pl dqTape (npAfter np1 tape1 4) (tape1.drop (4 * 4)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xb88#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x68#64) 4 ∗ ptsToUninit (spF + 0x5c#64) 8 ∗
        ptsToUninit (spF + 0x1600#64) 4 ∗ CoinsState pl dqTape np1 tape1 ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode
  have h1600_4 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have _ := h1600_4; intro spF
  have h5c_sp : ptsToUninit (spF + 0x5c#64) 8 = (ptsToUninit (spF + 0x5c#64) 4 ∗ ptsToUninit (spF + 0x60#64) 4) := by
    simp only [uninit_8_4, BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq h5c_sp]
  have hc0 : CoinsState pl dqTape np1 tape1 = CoinsState pl dqTape (npAfter np1 tape1 0) (tape1.drop (4 * 0)) := by dsimp only [npAfter]; simp
  let rb' : MachineRegs := { rb with sp := spF }
  rw [hc0, regs_eq_of_fields rb rb' (hsp := hsp)]; dsimp only [rb', spF]; clear hc0 h5c_sp
  have v0 := hpl.no_veneers handshakeInitiateAtom.id 0xb98; sym_steps to 0xb98; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 0 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v0
  have v1 := hpl.no_veneers handshakeInitiateAtom.id 0xbb4; sym_steps to 0xbb4; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 1 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v1
  have v2 := hpl.no_veneers handshakeInitiateAtom.id 0xbd0; sym_steps to 0xbd0; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 2 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v2
  have v3 := hpl.no_veneers handshakeInitiateAtom.id 0xbec; sym_steps to 0xbec; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 3 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v3
  sym_bind_regs rOut
  refine Reaches.mono_pre (by sep_perm) (hk rOut rfl ⟨rfl, rfl, rfl, rfl⟩ hsimd)

set_option maxHeartbeats 400000 in
private theorem initiate_coins_4_to_7 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (np1 : BitVec 64) (tape1 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem) (hsp : rb.sp = rb0.sp - 7408#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r8 : MachineRegs, let spF := rb0.sp - 7408#64
      r8.sp = spF → CoinsFrameEq rb r8 → SimdCsEq rb0 r8 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xc60#64)
        (ctx ∗ regsOwn r8 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x58#64) .full (drawWord tape1 3) ∗
          ptsToU32 (spF + 0x54#64) .full (drawWord tape1 4) ∗ ptsToU32 (spF + 0x50#64) .full (drawWord tape1 5) ∗
          ptsToU32 (spF + 0x4c#64) .full (drawWord tape1 6) ∗ ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 7) ∗
          CoinsState pl dqTape (npAfter np1 tape1 8) (tape1.drop (4 * 8)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xbf0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x4c#64) 16 ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 3) ∗ CoinsState pl dqTape (npAfter np1 tape1 4) (tape1.drop (4 * 4)) ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode
  have h1600_4 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have _ := h1600_4; intro spF
  have h4c_sp : ptsToUninit (spF + 0x4c#64) 16 =
      (ptsToUninit (spF + 0x4c#64) 4 ∗ ptsToUninit (spF + 0x50#64) 4 ∗ ptsToUninit (spF + 0x54#64) 4 ∗ ptsToUninit (spF + 0x58#64) 4) := by
    simp only [uninit_16_8, uninit_8_4, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  let rb' : MachineRegs := { rb with sp := spF }
  sep_rw [Entails.of_eq h4c_sp]; rw [regs_eq_of_fields rb rb' (hsp := hsp)]; dsimp only [rb', spF]; clear h4c_sp
  have v4 := hpl.no_veneers handshakeInitiateAtom.id 0xc08; sym_steps to 0xc08; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 4 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v4
  have v5 := hpl.no_veneers handshakeInitiateAtom.id 0xc24; sym_steps to 0xc24; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 5 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v5
  have v6 := hpl.no_veneers handshakeInitiateAtom.id 0xc40; sym_steps to 0xc40; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 6 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v6
  have v7 := hpl.no_veneers handshakeInitiateAtom.id 0xc5c; sym_steps to 0xc5c; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 7 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v7
  sym_bind_regs rOut
  refine Reaches.mono_pre (by sep_perm) (hk rOut rfl ⟨rfl, rfl, rfl, rfl⟩ hsimd)

set_option maxHeartbeats 400000 in
private theorem initiate_coins_8_to_11 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (np1 : BitVec 64) (tape1 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem) (hsp : rb.sp = rb0.sp - 7408#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r12 : MachineRegs, let spF := rb0.sp - 7408#64
      r12.sp = spF → CoinsFrameEq rb r12 → SimdCsEq rb0 r12 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xcd0#64)
        (ctx ∗ regsOwn r12 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x48#64) .full (drawWord tape1 7) ∗
          ptsToU32 (spF + 0x44#64) .full (drawWord tape1 8) ∗ ptsToU32 (spF + 0x40#64) .full (drawWord tape1 9) ∗
          ptsToU32 (spF + 0x3c#64) .full (drawWord tape1 10) ∗ ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 11) ∗
          CoinsState pl dqTape (npAfter np1 tape1 12) (tape1.drop (4 * 12)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xc60#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x3c#64) 16 ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 7) ∗ CoinsState pl dqTape (npAfter np1 tape1 8) (tape1.drop (4 * 8)) ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode
  have h1600_4 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have _ := h1600_4; intro spF
  have h3c_sp : ptsToUninit (spF + 0x3c#64) 16 =
      (ptsToUninit (spF + 0x3c#64) 4 ∗ ptsToUninit (spF + 0x40#64) 4 ∗ ptsToUninit (spF + 0x44#64) 4 ∗ ptsToUninit (spF + 0x48#64) 4) := by
    simp only [uninit_16_8, uninit_8_4, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  let rb' : MachineRegs := { rb with sp := spF }
  sep_rw [Entails.of_eq h3c_sp]; rw [regs_eq_of_fields rb rb' (hsp := hsp)]; dsimp only [rb', spF]; clear h3c_sp
  have v0 := hpl.no_veneers handshakeInitiateAtom.id 0xc78; sym_steps to 0xc78; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 8 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v0
  have v1 := hpl.no_veneers handshakeInitiateAtom.id 0xc94; sym_steps to 0xc94; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 9 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v1
  have v2 := hpl.no_veneers handshakeInitiateAtom.id 0xcb0; sym_steps to 0xcb0; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 10 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v2
  have v3 := hpl.no_veneers handshakeInitiateAtom.id 0xccc; sym_steps to 0xccc; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 11 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v3
  sym_bind_regs rOut
  refine Reaches.mono_pre (by sep_perm) (hk rOut rfl ⟨rfl, rfl, rfl, rfl⟩ hsimd)

set_option maxHeartbeats 400000 in
private theorem initiate_coins_12_to_15 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (np1 : BitVec 64) (tape1 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem) (hsp : rb.sp = rb0.sp - 7408#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r16 : MachineRegs, let spF := rb0.sp - 7408#64
      r16.sp = spF → CoinsFrameEq rb r16 → SimdCsEq rb0 r16 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xd40#64)
        (ctx ∗ regsOwn r16 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x38#64) .full (drawWord tape1 11) ∗
          ptsToU32 (spF + 0x34#64) .full (drawWord tape1 12) ∗ ptsToU32 (spF + 0x30#64) .full (drawWord tape1 13) ∗
          ptsToU32 (spF + 0x2c#64) .full (drawWord tape1 14) ∗ ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 15) ∗
          CoinsState pl dqTape (npAfter np1 tape1 16) (tape1.drop (4 * 16)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xcd0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x2c#64) 16 ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 11) ∗ CoinsState pl dqTape (npAfter np1 tape1 12) (tape1.drop (4 * 12)) ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode
  have h1600_4 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have _ := h1600_4; intro spF
  have h2c_sp : ptsToUninit (spF + 0x2c#64) 16 =
      (ptsToUninit (spF + 0x2c#64) 4 ∗ ptsToUninit (spF + 0x30#64) 4 ∗ ptsToUninit (spF + 0x34#64) 4 ∗ ptsToUninit (spF + 0x38#64) 4) := by
    simp only [uninit_16_8, uninit_8_4, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  let rb' : MachineRegs := { rb with sp := spF }
  sep_rw [Entails.of_eq h2c_sp]; rw [regs_eq_of_fields rb rb' (hsp := hsp)]; dsimp only [rb', spF]; clear h2c_sp
  have v4 := hpl.no_veneers handshakeInitiateAtom.id 0xce8; sym_steps to 0xce8; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 12 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v4
  have v5 := hpl.no_veneers handshakeInitiateAtom.id 0xd04; sym_steps to 0xd04; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 13 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v5
  have v6 := hpl.no_veneers handshakeInitiateAtom.id 0xd20; sym_steps to 0xd20; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 14 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v6
  have v7 := hpl.no_veneers handshakeInitiateAtom.id 0xd3c; sym_steps to 0xd3c; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 15 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v7
  sym_bind_regs rOut
  refine Reaches.mono_pre (by sep_perm) (hk rOut rfl ⟨rfl, rfl, rfl, rfl⟩ hsimd)

set_option maxHeartbeats 400000 in
private theorem initiate_coins_16_to_19 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (np1 : BitVec 64) (tape1 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem) (hsp : rb.sp = rb0.sp - 7408#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r20 : MachineRegs, let spF := rb0.sp - 7408#64
      r20.sp = spF → CoinsFrameEq rb r20 → SimdCsEq rb0 r20 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xdb0#64)
        (ctx ∗ regsOwn r20 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x28#64) .full (drawWord tape1 15) ∗
          ptsToU32 (spF + 0x24#64) .full (drawWord tape1 16) ∗ ptsToU32 (spF + 0x20#64) .full (drawWord tape1 17) ∗
          ptsToU32 (spF + 0x1c#64) .full (drawWord tape1 18) ∗ ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 19) ∗
          CoinsState pl dqTape (npAfter np1 tape1 20) (tape1.drop (4 * 20)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xd40#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x1c#64) 16 ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 15) ∗ CoinsState pl dqTape (npAfter np1 tape1 16) (tape1.drop (4 * 16)) ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode
  have h1600_4 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have _ := h1600_4; intro spF
  have h1c_sp : ptsToUninit (spF + 0x1c#64) 16 =
      (ptsToUninit (spF + 0x1c#64) 4 ∗ ptsToUninit (spF + 0x20#64) 4 ∗ ptsToUninit (spF + 0x24#64) 4 ∗ ptsToUninit (spF + 0x28#64) 4) := by
    simp only [uninit_16_8, uninit_8_4, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  let rb' : MachineRegs := { rb with sp := spF }
  sep_rw [Entails.of_eq h1c_sp]; rw [regs_eq_of_fields rb rb' (hsp := hsp)]; dsimp only [rb', spF]; clear h1c_sp
  have v0 := hpl.no_veneers handshakeInitiateAtom.id 0xd58; sym_steps to 0xd58; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 16 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v0
  have v1 := hpl.no_veneers handshakeInitiateAtom.id 0xd74; sym_steps to 0xd74; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 17 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v1
  have v2 := hpl.no_veneers handshakeInitiateAtom.id 0xd90; sym_steps to 0xd90; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 18 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v2
  have v3 := hpl.no_veneers handshakeInitiateAtom.id 0xdac; sym_steps to 0xdac; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 19 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v3
  sym_bind_regs rOut
  refine Reaches.mono_pre (by sep_perm) (hk rOut rfl ⟨rfl, rfl, rfl, rfl⟩ hsimd)

set_option maxHeartbeats 400000 in
private theorem initiate_coins_20_to_23 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (np1 : BitVec 64) (tape1 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem) (hsp : rb.sp = rb0.sp - 7408#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r24 : MachineRegs, let spF := rb0.sp - 7408#64
      r24.sp = spF → CoinsFrameEq rb r24 → SimdCsEq rb0 r24 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xe20#64)
        (ctx ∗ regsOwn r24 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x18#64) .full (drawWord tape1 19) ∗
          ptsToU32 (spF + 0x14#64) .full (drawWord tape1 20) ∗ ptsToU32 (spF + 0x10#64) .full (drawWord tape1 21) ∗
          ptsToU32 (spF + 0x0c#64) .full (drawWord tape1 22) ∗ ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 23) ∗
          CoinsState pl dqTape (npAfter np1 tape1 24) (tape1.drop (4 * 24)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xdb0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x0c#64) 16 ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 19) ∗ CoinsState pl dqTape (npAfter np1 tape1 20) (tape1.drop (4 * 20)) ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode
  have h1600_4 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have _ := h1600_4; intro spF
  have h0c_sp : ptsToUninit (spF + 0x0c#64) 16 =
      (ptsToUninit (spF + 0x0c#64) 4 ∗ ptsToUninit (spF + 0x10#64) 4 ∗ ptsToUninit (spF + 0x14#64) 4 ∗ ptsToUninit (spF + 0x18#64) 4) := by
    simp only [uninit_16_8, uninit_8_4, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  let rb' : MachineRegs := { rb with sp := spF }
  sep_rw [Entails.of_eq h0c_sp]; rw [regs_eq_of_fields rb rb' (hsp := hsp)]; dsimp only [rb', spF]; clear h0c_sp
  have v4 := hpl.no_veneers handshakeInitiateAtom.id 0xdc8; sym_steps to 0xdc8; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 20 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v4
  have v5 := hpl.no_veneers handshakeInitiateAtom.id 0xde4; sym_steps to 0xde4; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 21 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v5
  have v6 := hpl.no_veneers handshakeInitiateAtom.id 0xe00; sym_steps to 0xe00; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 22 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v6
  have v7 := hpl.no_veneers handshakeInitiateAtom.id 0xe1c; sym_steps to 0xe1c; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 23 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v7
  sym_bind_regs rOut
  refine Reaches.mono_pre (by sep_perm) (hk rOut rfl ⟨rfl, rfl, rfl, rfl⟩ hsimd)

set_option maxHeartbeats 400000 in
private theorem initiate_coins_24_to_27 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (sretPtr np1 : BitVec 64) (tape1 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rb.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx29 : rb.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r28 : MachineRegs, let spF := rb0.sp - 7408#64
      r28.sp = spF → r28.x19 = sretPtr → r28.x20 = spF + 0x348#64 → r28.x21 = spF + 0x388#64 →
      r28.x22 = (drawWord tape1 25).zeroExtend 64 → r28.x25 = (drawWord tape1 24).zeroExtend 64 →
      r28.x26 = (drawWord tape1 26).zeroExtend 64 → r28.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r28 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xe84#64)
        (ctx ∗ regsOwn r28 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x08#64) .full (drawWord tape1 23) ∗
          ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 27) ∗ CoinsState pl dqTape (npAfter np1 tape1 28) (tape1.drop (4 * 28)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xe20#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 4 ∗
        ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 23) ∗ CoinsState pl dqTape (npAfter np1 tape1 24) (tape1.drop (4 * 24)) ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode
  have h1600_4 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have _ := h1600_4; intro spF
  let rb' : MachineRegs := { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields rb rb' (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hsp)]; dsimp only [rb', spF]
  have v0 := hpl.no_veneers handshakeInitiateAtom.id 0xe38; sym_steps to 0xe38; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 24 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v0
  have v1 := hpl.no_veneers handshakeInitiateAtom.id 0xe50; sym_steps to 0xe50; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 25 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v1
  have v2 := hpl.no_veneers handshakeInitiateAtom.id 0xe68; sym_steps to 0xe68; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 26 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v2
  have v3 := hpl.no_veneers handshakeInitiateAtom.id 0xe80; sym_steps to 0xe80; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 27 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v3
  sym_bind_regs rOut
  refine Reaches.mono_pre (by sep_perm) (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl hsimd)

set_option maxHeartbeats 400000 in
private theorem initiate_coins_28_to_31 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (sretPtr np1 : BitVec 64) (tape1 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat) (_hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rb.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : rb.x22 = (drawWord tape1 25).zeroExtend 64) (hx25 : rb.x25 = (drawWord tape1 24).zeroExtend 64)
    (hx26 : rb.x26 = (drawWord tape1 26).zeroExtend 64) (hx29 : rb.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r32 : MachineRegs, let spF := rb0.sp - 7408#64
      r32.sp = spF → r32.x19 = sretPtr → r32.x20 = spF + 0x348#64 → r32.x21 = spF + 0x388#64 →
      r32.x22 = (drawWord tape1 25).zeroExtend 64 → r32.x23 = (drawWord tape1 27).zeroExtend 64 →
      r32.x24 = (drawWord tape1 30).zeroExtend 64 → r32.x25 = (drawWord tape1 24).zeroExtend 64 →
      r32.x26 = (drawWord tape1 26).zeroExtend 64 → r32.x27 = (drawWord tape1 28).zeroExtend 64 →
      r32.x28 = (drawWord tape1 29).zeroExtend 64 → r32.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r32 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xee4#64)
        (ctx ∗ regsOwn r32 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 31) ∗
          CoinsState pl dqTape (npAfter np1 tape1 32) (tape1.drop (4 * 32)) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xe84#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 27) ∗
        CoinsState pl dqTape (npAfter np1 tape1 28) (tape1.drop (4 * 28)) ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode
  have h1600_4 : ((rb0.sp - 7408#64) + 0x1600#64).toNat + 4 ≤ 2 ^ 64 := by bv_omega
  have _ := h1600_4; intro spF
  let rb' : MachineRegs := { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x22 := (drawWord tape1 25).zeroExtend 64, x25 := (drawWord tape1 24).zeroExtend 64, x26 := (drawWord tape1 26).zeroExtend 64, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields rb rb' (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h25 := hx25) (h26 := hx26) (h29 := hx29) (hsp := hsp)]; dsimp only [rb', spF]
  have v4 := hpl.no_veneers handshakeInitiateAtom.id 0xe98; sym_steps to 0xe98; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 28 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v4
  have v5 := hpl.no_veneers handshakeInitiateAtom.id 0xeb0; sym_steps to 0xeb0; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 29 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v5
  have v6 := hpl.no_veneers handshakeInitiateAtom.id 0xec8; sym_steps to 0xec8; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 30 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v6
  have v7 := hpl.no_veneers handshakeInitiateAtom.id 0xee0; sym_steps to 0xee0; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (hrm_coins4_step_ok dqTape ((rb0.sp - 7408#64) + 0x1600#64) np1 tape1 31 hpl hctx); have cs := ‹CalleeSavedPreserved _ _›; replace hsimd := simdCsEq_of_cs hsimd cs; clear cs v7
  sym_bind_regs rOut
  refine Reaches.mono_pre (by sep_perm) (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd)

set_option maxHeartbeats 400000 in
private theorem pack_part_a_ee4_to_f4c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 r32 : MachineRegs} {rem : Nat} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (tape1 : List (BitVec 8)) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat)
    (hsp : r32.sp = rb0.sp - 7408#64) (hx19 : r32.x19 = sretPtr) (hx20 : r32.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : r32.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx22 : r32.x22 = (drawWord tape1 25).zeroExtend 64) (hx23 : r32.x23 = (drawWord tape1 27).zeroExtend 64) (hx24 : r32.x24 = (drawWord tape1 30).zeroExtend 64)
    (hx25 : r32.x25 = (drawWord tape1 24).zeroExtend 64) (hx26 : r32.x26 = (drawWord tape1 26).zeroExtend 64) (hx27 : r32.x27 = (drawWord tape1 28).zeroExtend 64)
    (hx28 : r32.x28 = (drawWord tape1 29).zeroExtend 64) (hx29 : r32.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r32)
    (hk : ∀ rMid : MachineRegs, let spF := rb0.sp - 7408#64
      rMid.sp = spF → rMid.x0 = spF + 0x9c0#64 → rMid.x1 = spF + 0xfe0#64 →
      rMid.x19 = sretPtr → rMid.x20 = spF + 0x348#64 → rMid.x21 = spF + 0x388#64 → rMid.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rMid →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xf4c#64)
        (ctx ∗ regsOwn rMid ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x3c#64) 40 ∗ ptsToUninit (spF + 0x68#64) 4 ∗
          ptsToU8 (spF + 0xfe0#64) .full ((drawWord tape1 0).truncate 8) ∗ ptsToU8 (spF + 0xfe1#64) .full ((drawWord tape1 1).truncate 8) ∗ ptsToU8 (spF + 0xfe2#64) .full ((drawWord tape1 2).truncate 8) ∗ ptsToU8 (spF + 0xfe3#64) .full ((drawWord tape1 3).truncate 8) ∗
          ptsToU8 (spF + 0xfe4#64) .full ((drawWord tape1 4).truncate 8) ∗ ptsToU8 (spF + 0xfe5#64) .full ((drawWord tape1 5).truncate 8) ∗ ptsToU8 (spF + 0xfe6#64) .full ((drawWord tape1 6).truncate 8) ∗ ptsToU8 (spF + 0xfe7#64) .full ((drawWord tape1 7).truncate 8) ∗
          ptsToU8 (spF + 0xfe8#64) .full ((drawWord tape1 8).truncate 8) ∗ ptsToU8 (spF + 0xfe9#64) .full ((drawWord tape1 9).truncate 8) ∗ ptsToU8 (spF + 0xfea#64) .full ((drawWord tape1 10).truncate 8) ∗
          ptsToU8 (spF + 0xff8#64) .full ((drawWord tape1 24).truncate 8) ∗ ptsToU8 (spF + 0xff9#64) .full ((drawWord tape1 25).truncate 8) ∗ ptsToU8 (spF + 0xffa#64) .full ((drawWord tape1 26).truncate 8) ∗ ptsToU8 (spF + 0xffb#64) .full ((drawWord tape1 27).truncate 8) ∗
          ptsToU8 (spF + 0xffc#64) .full ((drawWord tape1 28).truncate 8) ∗ ptsToU8 (spF + 0xffd#64) .full ((drawWord tape1 29).truncate 8) ∗ ptsToU8 (spF + 0xffe#64) .full ((drawWord tape1 30).truncate 8) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xee4#64)
      (ctx ∗ regsOwn r32 ∗ StackBelow spF rem ∗ ptsToU32 (spF + 0x68#64) .full (drawWord tape1 0) ∗
        ptsToU32 (spF + 0x60#64) .full (drawWord tape1 1) ∗ ptsToU32 (spF + 0x5c#64) .full (drawWord tape1 2) ∗ ptsToU32 (spF + 0x58#64) .full (drawWord tape1 3) ∗ ptsToU32 (spF + 0x54#64) .full (drawWord tape1 4) ∗
        ptsToU32 (spF + 0x50#64) .full (drawWord tape1 5) ∗ ptsToU32 (spF + 0x4c#64) .full (drawWord tape1 6) ∗ ptsToU32 (spF + 0x48#64) .full (drawWord tape1 7) ∗ ptsToU32 (spF + 0x44#64) .full (drawWord tape1 8) ∗
        ptsToU32 (spF + 0x40#64) .full (drawWord tape1 9) ∗ ptsToU32 (spF + 0x3c#64) .full (drawWord tape1 10) ∗ ptsToUninit (spF + 0xfe0#64) 11 ∗ ptsToUninit (spF + 0xff8#64) 7 ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; clear hctx; intro spF
  have hu11 : ptsToUninit (spF + 0xfe0#64) 11 =
      (ptsToUninit (spF + 0xfe0#64) 1 ∗ ptsToUninit (spF + 0xfe1#64) 1 ∗ ptsToUninit (spF + 0xfe2#64) 1 ∗ ptsToUninit (spF + 0xfe3#64) 1 ∗
        ptsToUninit (spF + 0xfe4#64) 1 ∗ ptsToUninit (spF + 0xfe5#64) 1 ∗ ptsToUninit (spF + 0xfe6#64) 1 ∗ ptsToUninit (spF + 0xfe7#64) 1 ∗
        ptsToUninit (spF + 0xfe8#64) 1 ∗ ptsToUninit (spF + 0xfe9#64) 1 ∗ ptsToUninit (spF + 0xfea#64) 1) := by
    rw [ptsToUninit_add (m := 8) (n := 3) (by decide), ptsToUninit_add (addr := (spF + 0xfe0#64) + 8#64) (m := 2) (n := 1) (by decide)]
    simp only [uninit_8_4, uninit_4_2, uninit_2_1, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  have hu7 : ptsToUninit (spF + 0xff8#64) 7 =
      (ptsToUninit (spF + 0xff8#64) 1 ∗ ptsToUninit (spF + 0xff9#64) 1 ∗ ptsToUninit (spF + 0xffa#64) 1 ∗ ptsToUninit (spF + 0xffb#64) 1 ∗
        ptsToUninit (spF + 0xffc#64) 1 ∗ ptsToUninit (spF + 0xffd#64) 1 ∗ ptsToUninit (spF + 0xffe#64) 1) := by
    rw [ptsToUninit_add (m := 4) (n := 3) (by decide), ptsToUninit_add (addr := (spF + 0xff8#64) + 4#64) (m := 2) (n := 1) (by decide)]
    simp only [uninit_4_2, uninit_2_1, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  have hp5 : (ptsToU32 (spF + 0x3c#64) .full (drawWord tape1 10) ∗ ptsToU32 (spF + 0x40#64) .full (drawWord tape1 9) ∗ ptsToU32 (spF + 0x44#64) .full (drawWord tape1 8) ∗ ptsToU32 (spF + 0x48#64) .full (drawWord tape1 7) ∗
      ptsToU32 (spF + 0x4c#64) .full (drawWord tape1 6) ∗ ptsToU32 (spF + 0x50#64) .full (drawWord tape1 5) ∗ ptsToU32 (spF + 0x54#64) .full (drawWord tape1 4) ∗ ptsToU32 (spF + 0x58#64) .full (drawWord tape1 3) ∗
      ptsToU32 (spF + 0x5c#64) .full (drawWord tape1 2) ∗ ptsToU32 (spF + 0x60#64) .full (drawWord tape1 1)) ⊢
      ptsTo (spF + 0x3c#64) .full (leBytes32 (drawWord tape1 10) ++ leBytes32 (drawWord tape1 9)) ∗ ptsTo (spF + 0x44#64) .full (leBytes32 (drawWord tape1 8) ++ leBytes32 (drawWord tape1 7)) ∗
      ptsTo (spF + 0x4c#64) .full (leBytes32 (drawWord tape1 6) ++ leBytes32 (drawWord tape1 5)) ∗ ptsTo (spF + 0x54#64) .full (leBytes32 (drawWord tape1 4) ++ leBytes32 (drawWord tape1 3)) ∗
      ptsTo (spF + 0x5c#64) .full (leBytes32 (drawWord tape1 2) ++ leBytes32 (drawWord tape1 1)) := by
    simp only [← ptsToU32_pair_eq, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  sep_rw [Entails.of_eq hu11]; sep_rw [Entails.of_eq hu7]
  refine reaches_apply_sub hp5 (by sep_frame; exact Entails.rfl) ?_
  let r32' : MachineRegs := { r32 with sp := spF, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x22 := (drawWord tape1 25).zeroExtend 64, x23 := (drawWord tape1 27).zeroExtend 64, x24 := (drawWord tape1 30).zeroExtend 64, x25 := (drawWord tape1 24).zeroExtend 64, x26 := (drawWord tape1 26).zeroExtend 64, x27 := (drawWord tape1 28).zeroExtend 64, x28 := (drawWord tape1 29).zeroExtend 64, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields r32 r32' (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23) (h24 := hx24) (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29) (hsp := hsp)]; dsimp only [r32', spF]; clear hu11 hu7 hp5
  sym_steps to 0xf4c; sym_bind_regs rMid; dsimp only [ptsToU32]
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 10) ++ leBytes32 (drawWord tape1 9)) ((rb0.sp - 7408#64) + 0x3c#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 8) ++ leBytes32 (drawWord tape1 7)) ((rb0.sp - 7408#64) + 0x44#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 6) ++ leBytes32 (drawWord tape1 5)) ((rb0.sp - 7408#64) + 0x4c#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 4) ++ leBytes32 (drawWord tape1 3)) ((rb0.sp - 7408#64) + 0x54#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 2) ++ leBytes32 (drawWord tape1 1)) ((rb0.sp - 7408#64) + 0x5c#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 0)) ((rb0.sp - 7408#64) + 0x68#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
  have hm3c : ptsToUninit ((rb0.sp - 7408#64) + 0x3c#64) 40 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x3c#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x44#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x4c#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x54#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x5c#64) 8) := by
    rw [ptsToUninit_add (m := 32) (n := 8) (by decide)]; simp only [uninit_32_16, uninit_16_8, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  exact Reaches.mono_pre (by rw [hm3c]; sep_perm) (hk rMid rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem pack_part_b_f4c_to_fac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rMid : MachineRegs} {rem : Nat} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (sretPtr : BitVec 64) (tape1 : List (BitVec 8)) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat)
    (hsp : rMid.sp = rb0.sp - 7408#64) (hx0 : rMid.x0 = (rb0.sp - 7408#64) + 0x9c0#64) (hx1 : rMid.x1 = (rb0.sp - 7408#64) + 0xfe0#64)
    (hx19 : rMid.x19 = sretPtr) (hx20 : rMid.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rMid.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx29 : rMid.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rMid)
    (hk : ∀ rFac : MachineRegs, let spF := rb0.sp - 7408#64
      rFac.sp = spF → rFac.x0 = spF + 0x9c0#64 → rFac.x1 = spF + 0xfe0#64 → rFac.x8 = spF + 0x1600#64 →
      rFac.x19 = sretPtr → rFac.x20 = spF + 0x348#64 → rFac.x21 = spF + 0x388#64 → rFac.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rFac →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xfac#64)
        (ctx ∗ regsOwn rFac ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 52 ∗ ptsToUninit (spF + 0x1600#64) 4 ∗
          ptsToU8 (spF + 0xfeb#64) .full ((drawWord tape1 11).truncate 8) ∗ ptsToU8 (spF + 0xfec#64) .full ((drawWord tape1 12).truncate 8) ∗ ptsToU8 (spF + 0xfed#64) .full ((drawWord tape1 13).truncate 8) ∗ ptsToU8 (spF + 0xfee#64) .full ((drawWord tape1 14).truncate 8) ∗
          ptsToU8 (spF + 0xfef#64) .full ((drawWord tape1 15).truncate 8) ∗ ptsToU8 (spF + 0xff0#64) .full ((drawWord tape1 16).truncate 8) ∗ ptsToU8 (spF + 0xff1#64) .full ((drawWord tape1 17).truncate 8) ∗ ptsToU8 (spF + 0xff2#64) .full ((drawWord tape1 18).truncate 8) ∗
          ptsToU8 (spF + 0xff3#64) .full ((drawWord tape1 19).truncate 8) ∗ ptsToU8 (spF + 0xff4#64) .full ((drawWord tape1 20).truncate 8) ∗ ptsToU8 (spF + 0xff5#64) .full ((drawWord tape1 21).truncate 8) ∗ ptsToU8 (spF + 0xff6#64) .full ((drawWord tape1 22).truncate 8) ∗
          ptsToU8 (spF + 0xff7#64) .full ((drawWord tape1 23).truncate 8) ∗ ptsToU8 (spF + 0xfff#64) .full ((drawWord tape1 31).truncate 8) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xf4c#64)
      (ctx ∗ regsOwn rMid ∗ StackBelow spF rem ∗
        ptsToU32 (spF + 0x38#64) .full (drawWord tape1 11) ∗ ptsToU32 (spF + 0x34#64) .full (drawWord tape1 12) ∗ ptsToU32 (spF + 0x30#64) .full (drawWord tape1 13) ∗ ptsToU32 (spF + 0x2c#64) .full (drawWord tape1 14) ∗
        ptsToU32 (spF + 0x28#64) .full (drawWord tape1 15) ∗ ptsToU32 (spF + 0x24#64) .full (drawWord tape1 16) ∗ ptsToU32 (spF + 0x20#64) .full (drawWord tape1 17) ∗ ptsToU32 (spF + 0x1c#64) .full (drawWord tape1 18) ∗
        ptsToU32 (spF + 0x18#64) .full (drawWord tape1 19) ∗ ptsToU32 (spF + 0x14#64) .full (drawWord tape1 20) ∗ ptsToU32 (spF + 0x10#64) .full (drawWord tape1 21) ∗ ptsToU32 (spF + 0x0c#64) .full (drawWord tape1 22) ∗
        ptsToU32 (spF + 0x08#64) .full (drawWord tape1 23) ∗ ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 31) ∗ ptsToUninit (spF + 0xfeb#64) 13 ∗ ptsToUninit (spF + 0xfff#64) 1 ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; clear hctx; intro spF
  have hu13 : ptsToUninit (spF + 0xfeb#64) 13 =
      (ptsToUninit (spF + 0xfeb#64) 1 ∗ ptsToUninit (spF + 0xfec#64) 1 ∗ ptsToUninit (spF + 0xfed#64) 1 ∗ ptsToUninit (spF + 0xfee#64) 1 ∗
        ptsToUninit (spF + 0xfef#64) 1 ∗ ptsToUninit (spF + 0xff0#64) 1 ∗ ptsToUninit (spF + 0xff1#64) 1 ∗ ptsToUninit (spF + 0xff2#64) 1 ∗
        ptsToUninit (spF + 0xff3#64) 1 ∗ ptsToUninit (spF + 0xff4#64) 1 ∗ ptsToUninit (spF + 0xff5#64) 1 ∗ ptsToUninit (spF + 0xff6#64) 1 ∗ ptsToUninit (spF + 0xff7#64) 1) := by
    rw [ptsToUninit_add (m := 8) (n := 5) (by decide), ptsToUninit_add (addr := (spF + 0xfeb#64) + 8#64) (m := 4) (n := 1) (by decide)]
    simp only [uninit_8_4, uninit_4_2, uninit_2_1, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  have hp6 : (ptsToU32 (spF + 0x0c#64) .full (drawWord tape1 22) ∗ ptsToU32 (spF + 0x10#64) .full (drawWord tape1 21) ∗ ptsToU32 (spF + 0x14#64) .full (drawWord tape1 20) ∗ ptsToU32 (spF + 0x18#64) .full (drawWord tape1 19) ∗
      ptsToU32 (spF + 0x1c#64) .full (drawWord tape1 18) ∗ ptsToU32 (spF + 0x20#64) .full (drawWord tape1 17) ∗ ptsToU32 (spF + 0x24#64) .full (drawWord tape1 16) ∗ ptsToU32 (spF + 0x28#64) .full (drawWord tape1 15) ∗
      ptsToU32 (spF + 0x2c#64) .full (drawWord tape1 14) ∗ ptsToU32 (spF + 0x30#64) .full (drawWord tape1 13) ∗ ptsToU32 (spF + 0x34#64) .full (drawWord tape1 12) ∗ ptsToU32 (spF + 0x38#64) .full (drawWord tape1 11)) ⊢
      ptsTo (spF + 0x0c#64) .full (leBytes32 (drawWord tape1 22) ++ leBytes32 (drawWord tape1 21)) ∗ ptsTo (spF + 0x14#64) .full (leBytes32 (drawWord tape1 20) ++ leBytes32 (drawWord tape1 19)) ∗
      ptsTo (spF + 0x1c#64) .full (leBytes32 (drawWord tape1 18) ++ leBytes32 (drawWord tape1 17)) ∗ ptsTo (spF + 0x24#64) .full (leBytes32 (drawWord tape1 16) ++ leBytes32 (drawWord tape1 15)) ∗
      ptsTo (spF + 0x2c#64) .full (leBytes32 (drawWord tape1 14) ++ leBytes32 (drawWord tape1 13)) ∗ ptsTo (spF + 0x34#64) .full (leBytes32 (drawWord tape1 12) ++ leBytes32 (drawWord tape1 11)) := by
    simp only [← ptsToU32_pair_eq, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  sep_rw [Entails.of_eq hu13]
  refine reaches_apply_sub hp6 (by sep_frame; exact Entails.rfl) ?_
  let rMid' : MachineRegs := { rMid with sp := spF, x0 := spF + 0x9c0#64, x1 := spF + 0xfe0#64, x19 := sretPtr, x20 := spF + 0x348#64, x21 := spF + 0x388#64, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields rMid rMid' (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h29 := hx29) (hsp := hsp)]; dsimp only [rMid', spF]; clear hu13 hp6
  sym_steps to 0xfac; sym_bind_regs rFac; dsimp only [ptsToU32]
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 23)) ((rb0.sp - 7408#64) + 0x08#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 22) ++ leBytes32 (drawWord tape1 21)) ((rb0.sp - 7408#64) + 0x0c#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 20) ++ leBytes32 (drawWord tape1 19)) ((rb0.sp - 7408#64) + 0x14#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 18) ++ leBytes32 (drawWord tape1 17)) ((rb0.sp - 7408#64) + 0x1c#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 16) ++ leBytes32 (drawWord tape1 15)) ((rb0.sp - 7408#64) + 0x24#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 14) ++ leBytes32 (drawWord tape1 13)) ((rb0.sp - 7408#64) + 0x2c#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 12) ++ leBytes32 (drawWord tape1 11)) ((rb0.sp - 7408#64) + 0x34#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes32 (drawWord tape1 31)) ((rb0.sp - 7408#64) + 0x1600#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
  have hm08 : ptsToUninit ((rb0.sp - 7408#64) + 0x08#64) 52 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x08#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x0c#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x14#64) 8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x1c#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x24#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x2c#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x34#64) 8) := by
    rw [ptsToUninit_add (m := 4) (n := 48) (by decide), ptsToUninit_add (addr := ((rb0.sp - 7408#64) + 0x08#64) + 4#64) (m := 32) (n := 16) (by decide)]
    simp only [uninit_32_16, uninit_16_8, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  exact Reaches.mono_pre (by rw [hm08]; sep_perm) (hk rFac rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
theorem initiate_coins_all_b88_to_fac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {rem : Nat} {dqTape : Dfrac} {Keep : SepProp} {post : BitVec 64 → SepProp}
    (sretPtr np1 : BitVec 64) (tape1 : List (BitVec 8)) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 80 ≤ rem)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 7408#64) + 0x348#64) (hx21 : rb.x21 = (rb0.sp - 7408#64) + 0x388#64)
    (hx29 : rb.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ rFac : MachineRegs, let spF := rb0.sp - 7408#64
      rFac.sp = spF → rFac.x0 = spF + 0x9c0#64 → rFac.x1 = spF + 0xfe0#64 → rFac.x8 = spF + 0x1600#64 →
      rFac.x19 = sretPtr → rFac.x20 = spF + 0x348#64 → rFac.x21 = spF + 0x388#64 → rFac.x29 = spF + 0x1c90#64 → SimdCsEq rb0 rFac →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xfac#64)
        (ctx ∗ regsOwn rFac ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 0x5c ∗ ptsToUninit (spF + 0x68#64) 4 ∗
          ptsTo (spF + 0xfe0#64) .full (initKemCoins tape1) ∗ ptsToUninit (spF + 0x1600#64) 4 ∗
          CoinsState pl dqTape (np1 + BitVec.ofNat 64 (min tape1.length 128)) (tape1.drop 128) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0xb88#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x08#64) 0x5c ∗
        ptsToUninit (spF + 0x68#64) 4 ∗ ptsToUninit (spF + 0xfe0#64) 32 ∗ ptsToUninit (spF + 0x1600#64) 4 ∗ CoinsState pl dqTape np1 tape1 ∗ Keep) post := by
  intro spF
  have h08_sp : ptsToUninit (spF + 0x08#64) 0x5c =
      (ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗
        ptsToUninit (spF + 0x2c#64) 16 ∗ ptsToUninit (spF + 0x3c#64) 16 ∗ ptsToUninit (spF + 0x4c#64) 16 ∗ ptsToUninit (spF + 0x5c#64) 8) := by
    rw [ptsToUninit_add (m := 4) (n := 88) (by decide), ptsToUninit_add (addr := (spF + 0x08#64) + 4#64) (m := 64) (n := 24) (by decide),
      ptsToUninit_add (addr := ((spF + 0x08#64) + 4#64) + 64#64) (m := 16) (n := 8) (by decide), ptsToUninit_add (addr := (spF + 0x08#64) + 4#64) (m := 32) (n := 32) (by decide)]
    simp only [uninit_32_16, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  have hfe0_4 : ptsToUninit (spF + 0xfe0#64) 32 =
      (ptsToUninit (spF + 0xfe0#64) 11 ∗ ptsToUninit (spF + 0xfeb#64) 13 ∗ ptsToUninit (spF + 0xff8#64) 7 ∗ ptsToUninit (spF + 0xfff#64) 1) := by
    rw [ptsToUninit_add (m := 11) (n := 21) (by decide), ptsToUninit_add (addr := (spF + 0xfe0#64) + 11#64) (m := 13) (n := 8) (by decide),
      ptsToUninit_add (addr := ((spF + 0xfe0#64) + 11#64) + 13#64) (m := 7) (n := 1) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq h08_sp]; sep_rw [Entails.of_eq hfe0_4]; clear h08_sp hfe0_4
  let Ufe := ptsToUninit (spF + 0xfe0#64) 11 ∗ ptsToUninit (spF + 0xfeb#64) 13 ∗ ptsToUninit (spF + 0xff8#64) 7 ∗ ptsToUninit (spF + 0xfff#64) 1
  let B0a := ptsToU32 (spF + 0x68#64) .full (drawWord tape1 0) ∗ ptsToU32 (spF + 0x60#64) .full (drawWord tape1 1) ∗ ptsToU32 (spF + 0x5c#64) .full (drawWord tape1 2)
  let B0b := ptsToU32 (spF + 0x58#64) .full (drawWord tape1 3) ∗ ptsToU32 (spF + 0x54#64) .full (drawWord tape1 4) ∗ ptsToU32 (spF + 0x50#64) .full (drawWord tape1 5) ∗ ptsToU32 (spF + 0x4c#64) .full (drawWord tape1 6)
  let B8a := ptsToU32 (spF + 0x48#64) .full (drawWord tape1 7) ∗ ptsToU32 (spF + 0x44#64) .full (drawWord tape1 8) ∗ ptsToU32 (spF + 0x40#64) .full (drawWord tape1 9) ∗ ptsToU32 (spF + 0x3c#64) .full (drawWord tape1 10)
  let B8b := ptsToU32 (spF + 0x38#64) .full (drawWord tape1 11) ∗ ptsToU32 (spF + 0x34#64) .full (drawWord tape1 12) ∗ ptsToU32 (spF + 0x30#64) .full (drawWord tape1 13) ∗ ptsToU32 (spF + 0x2c#64) .full (drawWord tape1 14)
  let B16a := ptsToU32 (spF + 0x28#64) .full (drawWord tape1 15) ∗ ptsToU32 (spF + 0x24#64) .full (drawWord tape1 16) ∗ ptsToU32 (spF + 0x20#64) .full (drawWord tape1 17) ∗ ptsToU32 (spF + 0x1c#64) .full (drawWord tape1 18)
  let B16b := ptsToU32 (spF + 0x18#64) .full (drawWord tape1 19) ∗ ptsToU32 (spF + 0x14#64) .full (drawWord tape1 20) ∗ ptsToU32 (spF + 0x10#64) .full (drawWord tape1 21) ∗ ptsToU32 (spF + 0x0c#64) .full (drawWord tape1 22)
  let OutA := ptsToU8 (spF + 0xfe0#64) .full ((drawWord tape1 0).truncate 8) ∗ ptsToU8 (spF + 0xfe1#64) .full ((drawWord tape1 1).truncate 8) ∗ ptsToU8 (spF + 0xfe2#64) .full ((drawWord tape1 2).truncate 8) ∗ ptsToU8 (spF + 0xfe3#64) .full ((drawWord tape1 3).truncate 8) ∗ ptsToU8 (spF + 0xfe4#64) .full ((drawWord tape1 4).truncate 8) ∗ ptsToU8 (spF + 0xfe5#64) .full ((drawWord tape1 5).truncate 8) ∗ ptsToU8 (spF + 0xfe6#64) .full ((drawWord tape1 6).truncate 8) ∗ ptsToU8 (spF + 0xfe7#64) .full ((drawWord tape1 7).truncate 8) ∗ ptsToU8 (spF + 0xfe8#64) .full ((drawWord tape1 8).truncate 8) ∗ ptsToU8 (spF + 0xfe9#64) .full ((drawWord tape1 9).truncate 8) ∗ ptsToU8 (spF + 0xfea#64) .full ((drawWord tape1 10).truncate 8) ∗ ptsToU8 (spF + 0xff8#64) .full ((drawWord tape1 24).truncate 8) ∗ ptsToU8 (spF + 0xff9#64) .full ((drawWord tape1 25).truncate 8) ∗ ptsToU8 (spF + 0xffa#64) .full ((drawWord tape1 26).truncate 8) ∗ ptsToU8 (spF + 0xffb#64) .full ((drawWord tape1 27).truncate 8) ∗ ptsToU8 (spF + 0xffc#64) .full ((drawWord tape1 28).truncate 8) ∗ ptsToU8 (spF + 0xffd#64) .full ((drawWord tape1 29).truncate 8) ∗ ptsToU8 (spF + 0xffe#64) .full ((drawWord tape1 30).truncate 8)
  refine Reaches.mono_pre (by dsimp only [spF, Ufe]; sep_perm)
    (initiate_coins_0_to_3 (rb0 := rb0) (rb := rb) (rem := rem) (dqTape := dqTape)
      (Keep := ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗ ptsToUninit (spF + 0x2c#64) 16 ∗ ptsToUninit (spF + 0x3c#64) 16 ∗ ptsToUninit (spF + 0x4c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp hsimd fun r4 hsp4 cs4 simd4 => ?_)
  refine Reaches.mono_pre (by dsimp only [spF, B0a]; sep_perm)
    (initiate_coins_4_to_7 (rb0 := rb0) (rb := r4) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗ ptsToUninit (spF + 0x2c#64) 16 ∗ ptsToUninit (spF + 0x3c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp4 simd4 fun r8 hsp8 cs8 simd8 => ?_); replace cs8 := coinsFrameEq_trans cs4 cs8
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b]; sep_perm)
    (initiate_coins_8_to_11 (rb0 := rb0) (rb := r8) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗ ptsToUninit (spF + 0x2c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp8 simd8 fun r12 hsp12 cs12 simd12 => ?_); replace cs12 := coinsFrameEq_trans cs8 cs12
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a]; sep_perm)
    (initiate_coins_12_to_15 (rb0 := rb0) (rb := r12) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ ptsToUninit (spF + 0x1c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp12 simd12 fun r16 hsp16 cs16 simd16 => ?_); replace cs16 := coinsFrameEq_trans cs12 cs16
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a, B8b]; sep_perm)
    (initiate_coins_16_to_19 (rb0 := rb0) (rb := r16) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ B8b ∗ ptsToUninit (spF + 0x08#64) 4 ∗ ptsToUninit (spF + 0x0c#64) 16 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp16 simd16 fun r20 hsp20 cs20 simd20 => ?_); replace cs20 := coinsFrameEq_trans cs16 cs20
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a, B8b, B16a]; sep_perm)
    (initiate_coins_20_to_23 (rb0 := rb0) (rb := r20) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ B8b ∗ B16a ∗ ptsToUninit (spF + 0x08#64) 4 ∗ Ufe ∗ Keep)
      np1 tape1 hpl hctx hsp0 hf_le hrem hsp20 simd20 fun r24 hsp24 cs24 simd24 => ?_); replace cs24 := coinsFrameEq_trans cs20 cs24
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a, B8b, B16a, B16b]; sep_perm)
    (initiate_coins_24_to_27 (rb0 := rb0) (rb := r24) (rem := rem) (dqTape := dqTape)
      (Keep := B0a ∗ B0b ∗ B8a ∗ B8b ∗ B16a ∗ B16b ∗ Ufe ∗ Keep)
      sretPtr np1 tape1 hpl hctx hsp0 hf_le hrem
      hsp24 (cs24.1.trans hx19) (cs24.2.1.trans hx20) (cs24.2.2.1.trans hx21) (cs24.2.2.2.trans hx29) simd24
      fun r28 hsp28 h19_28 h20_28 h21_28 h22_28 h25_28 h26_28 h29_28 simd28 => ?_)
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (initiate_coins_28_to_31 (rb0 := rb0) (rb := r28) (rem := rem) (dqTape := dqTape)
      (Keep := ptsToU32 (spF + 0x08#64) .full (drawWord tape1 23) ∗ B0a ∗ B0b ∗ B8a ∗ B8b ∗ B16a ∗ B16b ∗ Ufe ∗ Keep)
      sretPtr np1 tape1 hpl hctx hsp0 hf_le hrem
      hsp28 h19_28 h20_28 h21_28 h22_28 h25_28 h26_28 h29_28 simd28
      fun r32 hsp32 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 simd32 => ?_)
  have hc32 : CoinsState pl dqTape (npAfter np1 tape1 32) (tape1.drop (4 * 32)) =
      CoinsState pl dqTape (np1 + BitVec.ofNat 64 (min tape1.length 128)) (tape1.drop 128) := rfl
  rw [hc32]; let CS32 := CoinsState pl dqTape (np1 + BitVec.ofNat 64 (min tape1.length 128)) (tape1.drop 128)
  refine Reaches.mono_pre (by dsimp only [spF, B0a, B0b, B8a, Ufe, CS32]; sep_perm)
    (pack_part_a_ee4_to_f4c (rb0 := rb0) (r32 := r32) (rem := rem)
      (Keep := ptsToU32 (spF + 0x08#64) .full (drawWord tape1 23) ∗ B8b ∗ B16a ∗ B16b ∗ ptsToU32 (spF + 0x1600#64) .full (drawWord tape1 31) ∗ ptsToUninit (spF + 0xfeb#64) 13 ∗ ptsToUninit (spF + 0xfff#64) 1 ∗ CS32 ∗ Keep)
      sretPtr tape1 hctx hsp0 hf_le hsp32 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 simd32
      fun rMid hspM h0M h1M h19M h20M h21M h29M simdM => ?_)
  refine Reaches.mono_pre (by dsimp only [spF, B8b, B16a, B16b, OutA]; sep_perm)
    (pack_part_b_f4c_to_fac (rb0 := rb0) (rMid := rMid) (rem := rem)
      (Keep := ptsToUninit (spF + 0x3c#64) 40 ∗ ptsToUninit (spF + 0x68#64) 4 ∗ OutA ∗ CS32 ∗ Keep)
      sretPtr tape1 hctx hsp0 hf_le hspM h0M h1M h19M h20M h21M h29M simdM
      fun rFac hspF h0 h1 h8 h19F h20F h21F h29F simdF => ?_)
  dsimp only [OutA, CS32]
  refine reaches_apply_sub (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using join_kem_coins_32 (spF + 0xfe0#64) tape1) (by sep_frame; exact Entails.rfl) ?_
  have hm_all : ptsToUninit (spF + 0x08#64) 0x5c = (ptsToUninit (spF + 0x08#64) 52 ∗ ptsToUninit (spF + 0x3c#64) 40) := by
    rw [ptsToUninit_add (m := 52) (n := 40) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Reaches.mono_pre (by rw [hm_all]; sep_perm) (hk rFac hspF h0 h1 h8 h19F h20F h21F h29F simdF)

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3a
