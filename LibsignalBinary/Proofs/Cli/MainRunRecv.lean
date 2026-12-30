/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.V5.Arm64Bridge
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.MainRun1b
import LibsignalBinary.Proofs.Cli.MainRunEpilogue
import LibsignalBinary.Proofs.Cli.MainRunRecv1
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRunReloc3
import LibsignalBinary.Proofs.Cli.StoresDropRec
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Common.FastSep
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `libsignal_cli::run` `Call::Recv` Arm (`Cli.MainRunRecv`)

ProofLib V5 symbolic-execution proofs for the `Call::Recv` arm (`B62..B67`, `B77..B80`,
`B101`) of `libsignal_cli::run`, connecting to `MainRunRecv1` (`B70`, `B102..B108`,
`B115..B116`, `B125`, `B127..B133`) and `MainRunEpilogue` (`B126`, `B306..B308`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Cli.MainRunRecv
open scoped LibsignalBinary.Proofs.Common.FastSep
open scoped LibsignalBinary.Proofs.Common.IpmBalance

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc sepConj_comm
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_mono bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.Pure (leBytes128_word128OfBytesLE leBytes64_word64OfBytesLE)
open ProofLib.V4 (AllocaId Val wpOps)
open ProofLib.Arm64.V5
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyAtom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open LibsignalBinary.Proofs.LinkBase (
  CliAllPlacement CliAllLoadedCtx
  cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_storesDrop
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own SignalMessageOwn SignalMessageResultOwn
  SignalProtocolErrorAnyOwn
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn StoresState StoresOwn CliRunResultOwn
  PreKeySignalMessageOwn PreKeySignalMessageOptOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement handshakeDecryptPrekeySym ratchetDecryptSignalSym
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  signalMessageTryFromSym pksmTryFromSym
)
open CryptoVerification.SignalSession (pksmParse)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom preKeyStoreVtAtom
  signedPreKeyStoreVtAtom kyberPreKeyStoreVtAtom
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  signalMessageTryFromSpec pksmTryFromSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliHrmModelOps handshakeDecryptPrekeySpec ratchetDecryptSignalSpec
)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  cst8Atom
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement CliStoresDropLoadedCtx
  cliDropGlueSignalMessageAtom cliDropGluePreKeySignalMessageAtom
)
open LibsignalBinary.Proofs.Cli.StoresDropRec (
  dropGlueSignalMessageSpec cli_drop_glue_signal_message_atom_ok
  dropGluePreKeySignalMessageSpec cli_drop_glue_pre_key_signal_message_atom_ok
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  VecU8Tail speOwn_to_any pksmParse_serialized_len
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  RawHeapBuf bupd_vecTail_to_raw
)
open LibsignalBinary.Proofs.Cli.MainRun1a (
  cliRunHintsSplit cliRunFnSplit runSymAddr runSymAddr_callee runSymAddr_sym
  runWpBlock runWpOps RunAbOk runRegsOfGprs runRegsOfSretAtSp
  run_wp_abi_0 run_wp_abi_sret run_wp_abi_sret_atSp run_ab0_add_ne_zero
)
open LibsignalBinary.Proofs.Cli.MainRun1b (
  sepExists_l pure_l bupd_elim_l bupd_merge bupd_elim_2 bupd_elim_3
  elimBupd_runWpBlock_of_head_ok
  bupd_forget_bytes bupd_forget_u64 leBytes128_append64
  dqHalf cliAddressOwn_split_w128 cliAddressOwn_of_w128
  cliAddressOwn_borrow_half bupd_cliAddressOwn_rejoin_half
)
open LibsignalBinary.Proofs.Cli.MainRunReloc (
  SpeDetached speAnyOwn_detach
)
open LibsignalBinary.Proofs.Cli.MainRunReloc3 (
  SmDetached smOwn_detach smOwn_reattach
  PksmDetached pksmOwn_detach pksmOwn_reattach
)
open LibsignalBinary.Proofs.Cli.MainRunRecv1 (
  run_b70_ok run_b130_ok run_b115_ok run_b116_ok run_b102_ok
)

/-! ## 1. Symbol-Address & Byte-Chunking Helpers -/

private theorem runSymAddr_22 (pl : LinkPlacement) :
    runSymAddr pl 22 = pl.atomAddr sessionStoreVtAtom.id := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 22) = none by decide]
  rw [show (cliRunHintsSplit.syms.find? fun s => s.sym == 22) =
    some { sym := 22, target := .atom sessionStoreVtAtom.id 0, addend := 0 } by decide]
  exact AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero pl _

private theorem runSymAddr_23 (pl : LinkPlacement) :
    runSymAddr pl 23 = pl.atomAddr identityStoreVtAtom.id := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 23) = none by decide]
  rw [show (cliRunHintsSplit.syms.find? fun s => s.sym == 23) =
    some { sym := 23, target := .atom identityStoreVtAtom.id 0, addend := 0 } by decide]
  exact AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero pl _

private theorem runSymAddr_33 (pl : LinkPlacement) :
    runSymAddr pl 33 = pl.atomAddr kyberPreKeyStoreVtAtom.id := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 33) = none by decide]
  rw [show (cliRunHintsSplit.syms.find? fun s => s.sym == 33) =
    some { sym := 33, target := .atom kyberPreKeyStoreVtAtom.id 0, addend := 0 } by decide]
  exact AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero pl _

private theorem runSymAddr_34 (pl : LinkPlacement) :
    runSymAddr pl 34 = pl.atomAddr preKeyStoreVtAtom.id := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 34) = none by decide]
  rw [show (cliRunHintsSplit.syms.find? fun s => s.sym == 34) =
    some { sym := 34, target := .atom preKeyStoreVtAtom.id 0, addend := 0 } by decide]
  exact AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero pl _

private theorem runSymAddr_35 (pl : LinkPlacement) :
    runSymAddr pl 35 = pl.atomAddr signedPreKeyStoreVtAtom.id := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 35) = none by decide]
  rw [show (cliRunHintsSplit.syms.find? fun s => s.sym == 35) =
    some { sym := 35, target := .atom signedPreKeyStoreVtAtom.id 0, addend := 0 } by decide]
  exact AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero pl _

private theorem runSymAddr_29 (pl : LinkPlacement) :
    runSymAddr pl 29 = pl.symAddr signalMessageTryFromSym := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 29) =
    some { sym := 29, target := .sym signalMessageTryFromSym false, addend := 0,
           ccId := 2, stackNeed := 0, flavor := .sysv } by decide]
  exact AtomSep.ObjLink.LinkPlacement.resolveTarget_sym_zero pl signalMessageTryFromSym false

private theorem runSymAddr_32 (pl : LinkPlacement) :
    runSymAddr pl 32 = pl.symAddr pksmTryFromSym := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 32) =
    some { sym := 32, target := .sym pksmTryFromSym false, addend := 0,
           ccId := 2, stackNeed := 0, flavor := .sysv } by decide]
  exact AtomSep.ObjLink.LinkPlacement.resolveTarget_sym_zero pl pksmTryFromSym false

private theorem runSymAddr_36 (pl : LinkPlacement) :
    runSymAddr pl 36 = pl.symAddr handshakeDecryptPrekeySym := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 36) =
    some { sym := 36, target := .sym handshakeDecryptPrekeySym false, addend := 0,
           ccId := 14, stackNeed := 0, flavor := .sysv } by decide]
  exact AtomSep.ObjLink.LinkPlacement.resolveTarget_sym_zero pl handshakeDecryptPrekeySym false

private theorem runSymAddr_37 (pl : LinkPlacement) :
    runSymAddr pl 37 = pl.atomAddr cliDropGluePreKeySignalMessageAtom.id := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 37) =
    some { sym := 37, target := .atom cliDropGluePreKeySignalMessageAtom.id 0, addend := 0,
           ccId := 7, stackNeed := 0, flavor := .sysv } by decide]
  exact AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero pl _

private theorem runSymAddr_39 (pl : LinkPlacement) :
    runSymAddr pl 39 = pl.symAddr ratchetDecryptSignalSym := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 39) =
    some { sym := 39, target := .sym ratchetDecryptSignalSym false, addend := 0,
           ccId := 16, stackNeed := 0, flavor := .sysv } by decide]
  exact AtomSep.ObjLink.LinkPlacement.resolveTarget_sym_zero pl ratchetDecryptSignalSym false

private theorem runSymAddr_40 (pl : LinkPlacement) :
    runSymAddr pl 40 = pl.atomAddr cliDropGlueSignalMessageAtom.id := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 40) =
    some { sym := 40, target := .atom cliDropGlueSignalMessageAtom.id 0, addend := 0,
           ccId := 7, stackNeed := 0, flavor := .sysv } by decide]
  exact AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero pl _

private theorem leBytes64_word64_exact {bs : List (BitVec 8)} (h8 : bs.length = 8) :
    leBytes64 (word64OfBytesLE bs 0) = bs := by
  have h := leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega)] at h
  exact h

private theorem leBytes128_word128_exact {bs : List (BitVec 8)} (h16 : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  have h := leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega)] at h
  exact h

private theorem ptsTo_cons_byte (p : BitVec 64) (dq : Dfrac) (b : BitVec 8) (rest : List (BitVec 8))
    (hLen : 1 + rest.length ≤ 2 ^ 64) :
    ptsTo p dq (b :: rest) = ptsToU8 p dq b ∗ ptsTo (p + 1#64) dq rest := by
  have hApp := ptsTo_append (addr := p) (dq := dq) (bs1 := [b]) (bs2 := rest) (by simp; omega)
  simpa [ptsToU8] using hApp

private theorem ptsTo_pair64 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsTo p .full (leBytes128 (b ++ a)) := by
  rw [leBytes128_append64]
  dsimp only [ptsToU64]
  rw [ptsTo_append (addr := p) (by simp [leBytes64])]
  rw [show (leBytes64 a).length = 8 from rfl]

private theorem ptsTo_split_48_3x16 (p : BitVec 64) (bs48 : List (BitVec 8))
    (h48 : bs48.length = 48) :
    ptsTo p .full bs48 =
      ptsTo p .full (leBytes128 (word128OfBytesLE (bs48.take 16) 0)) ∗
      ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE ((bs48.drop 16).take 16) 0)) ∗
      ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 32) 0)) := by
  rw [leBytes128_word128_exact (by simp [h48]),
      leBytes128_word128_exact (by simp [h48]),
      leBytes128_word128_exact (by simp [h48])]
  have h1 : bs48 = bs48.take 16 ++ bs48.drop 16 := (List.take_append_drop 16 bs48).symm
  have h2 : bs48.drop 16 = (bs48.drop 16).take 16 ++ (bs48.drop 16).drop 16 :=
    (List.take_append_drop 16 (bs48.drop 16)).symm
  have hdrop : (bs48.drop 16).drop 16 = bs48.drop 32 := by rw [List.drop_drop]
  have hl1 : (bs48.take 16).length = 16 := by simp [h48]
  have hl2 : ((bs48.drop 16).take 16).length = 16 := by simp [h48]
  have hl3 : (bs48.drop 32).length = 16 := by simp [h48]
  conv_lhs => rw [h1, h2, hdrop]
  rw [ptsTo_append (addr := p) (by rw [List.length_append]; omega), hl1]
  rw [show p + BitVec.ofNat 64 16 = p + 16#64 by bv_omega]
  rw [ptsTo_append (addr := p + 16#64) (by omega), hl2]
  rw [show (p + 16#64) + BitVec.ofNat 64 16 = p + 32#64 by bv_omega]

private theorem ptsTo_split_40_16_16_8 (p : BitVec 64) (bs40 : List (BitVec 8))
    (h40 : bs40.length = 40) :
    ptsTo p .full bs40 =
      ptsTo p .full (leBytes128 (word128OfBytesLE (bs40.take 16) 0)) ∗
      ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE ((bs40.drop 16).take 16) 0)) ∗
      ptsToU64 (p + 32#64) .full (word64OfBytesLE (bs40.drop 32) 0) := by
  dsimp only [ptsToU64]
  rw [leBytes128_word128_exact (by simp [h40]),
      leBytes128_word128_exact (by simp [h40]),
      leBytes64_word64_exact (by simp [h40])]
  have h1 : bs40 = bs40.take 16 ++ bs40.drop 16 := (List.take_append_drop 16 bs40).symm
  have h2 : bs40.drop 16 = (bs40.drop 16).take 16 ++ (bs40.drop 16).drop 16 :=
    (List.take_append_drop 16 (bs40.drop 16)).symm
  have hdrop : (bs40.drop 16).drop 16 = bs40.drop 32 := by rw [List.drop_drop]
  have hl1 : (bs40.take 16).length = 16 := by simp [h40]
  have hl2 : ((bs40.drop 16).take 16).length = 16 := by simp [h40]
  have hl3 : (bs40.drop 32).length = 8 := by simp [h40]
  conv_lhs => rw [h1, h2, hdrop]
  rw [ptsTo_append (addr := p) (by rw [List.length_append]; omega), hl1]
  rw [show p + BitVec.ofNat 64 16 = p + 16#64 by bv_omega]
  rw [ptsTo_append (addr := p + 16#64) (by omega), hl2]
  rw [show (p + 16#64) + BitVec.ofNat 64 16 = p + 32#64 by bv_omega]

/-- Splits a 120-byte buffer into `[w0 : w64, q0..q6 : 7 × w128]`. -/
private theorem ptsTo_split_120 (p : BitVec 64) (bs : List (BitVec 8)) (h120 : bs.length = 120) :
    ptsTo p .full bs =
      ptsToU64 p .full (word64OfBytesLE bs 0) ∗
      ptsTo (p + 8#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 8).take 16) 0)) ∗
      ptsTo (p + 24#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 24).take 16) 0)) ∗
      ptsTo (p + 40#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 40).take 16) 0)) ∗
      ptsTo (p + 56#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 56).take 16) 0)) ∗
      ptsTo (p + 72#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 72).take 16) 0)) ∗
      ptsTo (p + 88#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 88).take 16) 0)) ∗
      ptsTo (p + 104#64) .full (leBytes128 (word128OfBytesLE (bs.drop 104) 0)) := by
  have hStep : ∀ (q : BitVec 64) (xs : List (BitVec 8)) (n : Nat),
      n ≤ xs.length → xs.length ≤ 2 ^ 64 →
      ptsTo q .full xs = ptsTo q .full (xs.take n) ∗ ptsTo (q + BitVec.ofNat 64 n) .full (xs.drop n) := by
    intro q xs n hn hle
    have hx : xs = xs.take n ++ xs.drop n := (List.take_append_drop n xs).symm
    have hl : (xs.take n).length = n := by simp [Nat.min_eq_left hn]
    conv_lhs => rw [hx]
    rw [ptsTo_append (addr := q) (by rw [← List.length_append, ← hx]; exact hle), hl]
  have hw0 : ptsTo p .full (bs.take 8) = ptsToU64 p .full (word64OfBytesLE bs 0) := by
    dsimp only [ptsToU64]
    have h := leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
    rw [List.drop_zero] at h; rw [h]
  rw [hStep p bs 8 (by omega) (by omega), hw0]
  rw [hStep (p + 8#64) (bs.drop 8) 16 (by simp [h120]) (by simp [h120]), List.drop_drop]
  rw [hStep (p + 8#64 + 16#64) (bs.drop 24) 16 (by simp [h120]) (by simp [h120]), List.drop_drop]
  rw [hStep (p + 8#64 + 16#64 + 16#64) (bs.drop 40) 16 (by simp [h120]) (by simp [h120]), List.drop_drop]
  rw [hStep (p + 8#64 + 16#64 + 16#64 + 16#64) (bs.drop 56) 16 (by simp [h120]) (by simp [h120]), List.drop_drop]
  rw [hStep (p + 8#64 + 16#64 + 16#64 + 16#64 + 16#64) (bs.drop 72) 16 (by simp [h120]) (by simp [h120]), List.drop_drop]
  rw [hStep (p + 8#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (bs.drop 88) 16 (by simp [h120]) (by simp [h120]), List.drop_drop]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [leBytes128_word128_exact (by simp [h120]),
      leBytes128_word128_exact (by simp [h120]),
      leBytes128_word128_exact (by simp [h120]),
      leBytes128_word128_exact (by simp [h120]),
      leBytes128_word128_exact (by simp [h120]),
      leBytes128_word128_exact (by simp [h120]),
      leBytes128_word128_exact (by simp [h120])]

/-- Recursive 8-byte word list splitting: `ptsTo p .full (ws.flatMap leBytes64)` = iterated `ptsToU64`. -/
private def ptsToWords64 (p : BitVec 64) : List (BitVec 64) → SepProp
  | [] => emp
  | w :: rest => ptsToU64 p .full w ∗ ptsToWords64 (p + 8#64) rest

private theorem ptsToWords64_eq_ptsTo (p : BitVec 64) (ws : List (BitVec 64))
    (hLen : 8 * ws.length ≤ 2 ^ 64) :
    ptsToWords64 p ws = ptsTo p .full (ws.flatMap leBytes64) := by
  induction ws generalizing p with
  | nil => simp [ptsToWords64, AtomSep.ptsTo_nil]
  | cons w rest ih =>
    simp only [ptsToWords64, List.flatMap_cons]
    have hL : ∀ l : List (BitVec 64), (l.flatMap leBytes64).length = 8 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons w' tl ih2 =>
        rw [List.flatMap_cons, List.length_append, ih2, show (leBytes64 w').length = 8 from rfl]
        simp only [List.length_cons]
        omega
    rw [ih (p + 8#64) (by simp at hLen; omega)]
    dsimp only [ptsToU64]
    rw [ptsTo_append (addr := p) (by simp [leBytes64, hL rest]; simp at hLen; omega)]
    rw [show (leBytes64 w).length = 8 from rfl]

private theorem bytes_to_words64 :
    ∀ (n : Nat) (bs : List (BitVec 8)), bs.length = 8 * n →
      ∃ ws : List (BitVec 64), ws.length = n ∧ ws.flatMap leBytes64 = bs ∧
        (n > 0 → ws.head! = word64OfBytesLE bs 0) := by
  intro n
  induction n with
  | zero =>
    intro bs h
    have hNil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], rfl, by simp [hNil], fun h0 => by omega⟩
  | succ k ih =>
    intro bs h
    have h1 : (bs.drop 8).length = 8 * k := by simp [h]; omega
    obtain ⟨ws, hwLen, hwFlat, _⟩ := ih (bs.drop 8) h1
    let w0 := word64OfBytesLE bs 0
    refine ⟨w0 :: ws, by simp [hwLen], ?_, fun _ => rfl⟩
    simp only [List.flatMap_cons, hwFlat]
    have hTake : leBytes64 w0 = bs.take 8 := by
      have hh := leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
      rw [List.drop_zero] at hh; exact hh
    rw [hTake, List.take_append_drop]

/-- Splits `ptsTo p .full bs` (`bs.length = 248 = 31 * 8`) into `w0, w1, (w2,w3), (w4,w5), w6, (w7,w8)..(w29,w30)`. -/
private theorem bs248_to_31words (bs : List (BitVec 8)) (h248 : bs.length = 248) :
    ∃ (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
       w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 : BitVec 64),
      w0 = word64OfBytesLE bs 0 ∧
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
       w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30].flatMap leBytes64 = bs := by
  obtain ⟨ws, hLen, hFlat, hHead⟩ := bytes_to_words64 31 bs (by omega)
  rcases ws with _ | ⟨w0, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w1, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w2, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w3, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w4, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w5, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w6, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w7, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w8, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w9, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w10, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w11, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w12, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w13, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w14, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w15, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w16, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w17, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w18, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w19, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w20, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w21, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w22, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w23, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w24, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w25, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w26, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w27, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w28, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w29, ws⟩; · simp at hLen
  rcases ws with _ | ⟨w30, ws⟩; · simp at hLen
  rcases ws with _ | ⟨_, _⟩
  · exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
      w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30,
      hHead (by omega), hFlat⟩
  · simp at hLen

/-- Re-chunks a 248-byte `ptsTo` into `w0, w1, (w2,w3), (w4,w5), w6, (w7,w8)..(w29,w30)` (for `B77`+`B78`). -/
private theorem ptsTo_248_b77_layout (p : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
     w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 : BitVec 64) :
    ptsTo p .full ([w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
      w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30].flatMap leBytes64) =
      ptsToU64 p .full w0 ∗
      ptsToU64 (p + 8#64) .full w1 ∗
      ptsTo (p + 16#64) .full (leBytes128 (w3 ++ w2)) ∗
      ptsTo (p + 32#64) .full (leBytes128 (w5 ++ w4)) ∗
      ptsToU64 (p + 48#64) .full w6 ∗
      ptsTo (p + 56#64) .full (leBytes128 (w8 ++ w7)) ∗
      ptsTo (p + 72#64) .full (leBytes128 (w10 ++ w9)) ∗
      ptsTo (p + 88#64) .full (leBytes128 (w12 ++ w11)) ∗
      ptsTo (p + 104#64) .full (leBytes128 (w14 ++ w13)) ∗
      ptsTo (p + 120#64) .full (leBytes128 (w16 ++ w15)) ∗
      ptsTo (p + 136#64) .full (leBytes128 (w18 ++ w17)) ∗
      ptsTo (p + 152#64) .full (leBytes128 (w20 ++ w19)) ∗
      ptsTo (p + 168#64) .full (leBytes128 (w22 ++ w21)) ∗
      ptsTo (p + 184#64) .full (leBytes128 (w24 ++ w23)) ∗
      ptsTo (p + 200#64) .full (leBytes128 (w26 ++ w25)) ∗
      ptsTo (p + 216#64) .full (leBytes128 (w28 ++ w27)) ∗
      ptsTo (p + 232#64) .full (leBytes128 (w30 ++ w29)) := by
  rw [← ptsToWords64_eq_ptsTo p _ (by simp)]
  dsimp only [ptsToWords64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp]
  rw [← ptsTo_pair64 (p + 16#64), ← ptsTo_pair64 (p + 32#64),
      ← ptsTo_pair64 (p + 56#64), ← ptsTo_pair64 (p + 72#64),
      ← ptsTo_pair64 (p + 88#64), ← ptsTo_pair64 (p + 104#64),
      ← ptsTo_pair64 (p + 120#64), ← ptsTo_pair64 (p + 136#64),
      ← ptsTo_pair64 (p + 152#64), ← ptsTo_pair64 (p + 168#64),
      ← ptsTo_pair64 (p + 184#64), ← ptsTo_pair64 (p + 200#64),
      ← ptsTo_pair64 (p + 216#64), ← ptsTo_pair64 (p + 232#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-- Re-chunks a 248-byte `ptsTo` into `w0, w1, (w2,w3), (w4,w5), (w6,w7)..(w28,w29), w30` (for `B80`!). -/
private theorem ptsTo_248_b80_layout (p : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
     w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 : BitVec 64) :
    ptsTo p .full ([w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
      w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30].flatMap leBytes64) =
      ptsToU64 p .full w0 ∗
      ptsToU64 (p + 8#64) .full w1 ∗
      ptsTo (p + 16#64) .full (leBytes128 (w3 ++ w2)) ∗
      ptsTo (p + 32#64) .full (leBytes128 (w5 ++ w4)) ∗
      ptsTo (p + 48#64) .full (leBytes128 (w7 ++ w6)) ∗
      ptsTo (p + 64#64) .full (leBytes128 (w9 ++ w8)) ∗
      ptsTo (p + 80#64) .full (leBytes128 (w11 ++ w10)) ∗
      ptsTo (p + 96#64) .full (leBytes128 (w13 ++ w12)) ∗
      ptsTo (p + 112#64) .full (leBytes128 (w15 ++ w14)) ∗
      ptsTo (p + 128#64) .full (leBytes128 (w17 ++ w16)) ∗
      ptsTo (p + 144#64) .full (leBytes128 (w19 ++ w18)) ∗
      ptsTo (p + 160#64) .full (leBytes128 (w21 ++ w20)) ∗
      ptsTo (p + 176#64) .full (leBytes128 (w23 ++ w22)) ∗
      ptsTo (p + 192#64) .full (leBytes128 (w25 ++ w24)) ∗
      ptsTo (p + 208#64) .full (leBytes128 (w27 ++ w26)) ∗
      ptsTo (p + 224#64) .full (leBytes128 (w29 ++ w28)) ∗
      ptsToU64 (p + 240#64) .full w30 := by
  rw [← ptsToWords64_eq_ptsTo p _ (by simp)]
  dsimp only [ptsToWords64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp]
  rw [← ptsTo_pair64 (p + 16#64), ← ptsTo_pair64 (p + 32#64),
      ← ptsTo_pair64 (p + 48#64), ← ptsTo_pair64 (p + 64#64),
      ← ptsTo_pair64 (p + 80#64), ← ptsTo_pair64 (p + 96#64),
      ← ptsTo_pair64 (p + 112#64), ← ptsTo_pair64 (p + 128#64),
      ← ptsTo_pair64 (p + 144#64), ← ptsTo_pair64 (p + 160#64),
      ← ptsTo_pair64 (p + 176#64), ← ptsTo_pair64 (p + 192#64),
      ← ptsTo_pair64 (p + 208#64), ← ptsTo_pair64 (p + 224#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-- Re-chunks the 200-byte scratch buffer at `p` (`ab 0 + 6000#64`) from `B78`'s 8-byte-shifted
    writes `[w6, (w7,w8), ..., (w29,w30)]` to `B78`'s 16-byte-aligned reads
    `[(w6,w7), (w8,w9), ..., (w28,w29), w30]`. -/
private theorem ptsTo_rechunk_200 (p : BitVec 64)
    (w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
     w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 : BitVec 64) :
    (ptsToU64 p .full w6 ∗
      ptsTo (p + 8#64) .full (leBytes128 (w8 ++ w7)) ∗
      ptsTo (p + 24#64) .full (leBytes128 (w10 ++ w9)) ∗
      ptsTo (p + 40#64) .full (leBytes128 (w12 ++ w11)) ∗
      ptsTo (p + 56#64) .full (leBytes128 (w14 ++ w13)) ∗
      ptsTo (p + 72#64) .full (leBytes128 (w16 ++ w15)) ∗
      ptsTo (p + 88#64) .full (leBytes128 (w18 ++ w17)) ∗
      ptsTo (p + 104#64) .full (leBytes128 (w20 ++ w19)) ∗
      ptsTo (p + 120#64) .full (leBytes128 (w22 ++ w21)) ∗
      ptsTo (p + 136#64) .full (leBytes128 (w24 ++ w23)) ∗
      ptsTo (p + 152#64) .full (leBytes128 (w26 ++ w25)) ∗
      ptsTo (p + 168#64) .full (leBytes128 (w28 ++ w27)) ∗
      ptsTo (p + 184#64) .full (leBytes128 (w30 ++ w29))) =
    (ptsTo p .full (leBytes128 (w7 ++ w6)) ∗
      ptsTo (p + 16#64) .full (leBytes128 (w9 ++ w8)) ∗
      ptsTo (p + 32#64) .full (leBytes128 (w11 ++ w10)) ∗
      ptsTo (p + 48#64) .full (leBytes128 (w13 ++ w12)) ∗
      ptsTo (p + 64#64) .full (leBytes128 (w15 ++ w14)) ∗
      ptsTo (p + 80#64) .full (leBytes128 (w17 ++ w16)) ∗
      ptsTo (p + 96#64) .full (leBytes128 (w19 ++ w18)) ∗
      ptsTo (p + 112#64) .full (leBytes128 (w21 ++ w20)) ∗
      ptsTo (p + 128#64) .full (leBytes128 (w23 ++ w22)) ∗
      ptsTo (p + 144#64) .full (leBytes128 (w25 ++ w24)) ∗
      ptsTo (p + 160#64) .full (leBytes128 (w27 ++ w26)) ∗
      ptsTo (p + 176#64) .full (leBytes128 (w29 ++ w28)) ∗
      ptsToU64 (p + 192#64) .full w30) := by
  rw [← ptsTo_pair64 (p + 8#64), ← ptsTo_pair64 (p + 24#64),
      ← ptsTo_pair64 (p + 40#64), ← ptsTo_pair64 (p + 56#64),
      ← ptsTo_pair64 (p + 72#64), ← ptsTo_pair64 (p + 88#64),
      ← ptsTo_pair64 (p + 104#64), ← ptsTo_pair64 (p + 120#64),
      ← ptsTo_pair64 (p + 136#64), ← ptsTo_pair64 (p + 152#64),
      ← ptsTo_pair64 (p + 168#64), ← ptsTo_pair64 (p + 184#64)]
  rw [← ptsTo_pair64 p, ← ptsTo_pair64 (p + 16#64),
      ← ptsTo_pair64 (p + 32#64), ← ptsTo_pair64 (p + 48#64),
      ← ptsTo_pair64 (p + 64#64), ← ptsTo_pair64 (p + 80#64),
      ← ptsTo_pair64 (p + 96#64), ← ptsTo_pair64 (p + 112#64),
      ← ptsTo_pair64 (p + 128#64), ← ptsTo_pair64 (p + 144#64),
      ← ptsTo_pair64 (p + 160#64), ← ptsTo_pair64 (p + 176#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private def ptsTo16s (p : BitVec 64) : List (BitVec 128) → SepProp
  | [] => emp
  | v :: rest => ptsTo p .full (leBytes128 v) ∗ ptsTo16s (p + 16#64) rest

private theorem bupd_forget_uninit_block_16s (p : BitVec 64) :
    ∀ (qs : List (BitVec 128)), 16 * qs.length ≤ 2 ^ 64 →
      ptsTo16s p qs ⊢ |==> ptsToUninit p (16 * qs.length) := by
  intro qs
  induction qs generalizing p with
  | nil => intro _; simp [ptsTo16s, AtomSep.ptsToUninit_zero]; exact bupd_intro _
  | cons v rest ih =>
    intro hLen
    simp only [ptsTo16s, List.length_cons] at hLen ⊢
    have h1 := bupd_forget_bytes (n := 16) p (leBytes128 v) (AtomSep.byteLen_leBytes128 v)
    have h2 := ih (p + 16#64) (by omega)
    refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    have hEq := ptsToUninit_add (addr := p) (m := 16) (n := 16 * rest.length) (by omega)
    rw [show 16 * (rest.length + 1) = 16 + 16 * rest.length by omega]
    exact Entails.of_eq hEq.symm

private theorem bupd_forget_u64_5 (p w0 w1 w2 w3 w4 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU64 (p + 24#64) .full w3 ∗ ptsToU64 (p + 32#64) .full w4) ⊢ |==> ptsToUninit p 40 := by
  have h0 := bupd_forget_u64 p w0
  have h1 := bupd_forget_u64 (p + 8#64) w1
  have h2 := bupd_forget_u64 (p + 16#64) w2
  have h3 := bupd_forget_u64 (p + 24#64) w3
  have h4 := bupd_forget_u64 (p + 32#64) w4
  refine Entails.trans (sepConj_mono h0 (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3 h4)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) ?_
  refine Entails.trans (bupd_merge _ _) (bupd_mono ?_)
  rw [ptsToUninit_add (addr := p) (m := 8) (n := 32) (by decide),
      ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := (p + 8#64) + 8#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := ((p + 8#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.rfl

private theorem ptsTo_stackArgs_5 (p a0 a1 a2 a3 a4 : BitVec 64) :
    (ptsToU64 p .full a0 ∗ ptsToU64 (p + 8#64) .full a1 ∗ ptsToU64 (p + 16#64) .full a2 ∗
      ptsToU64 (p + 24#64) .full a3 ∗ ptsToU64 (p + 32#64) .full a4) =
      ptsTo p .full (leBytes64 a0 ++ leBytes64 a1 ++ leBytes64 a2 ++ leBytes64 a3 ++ leBytes64 a4) := by
  have h := ptsToWords64_eq_ptsTo p [a0, a1, a2, a3, a4] (by simp)
  dsimp only [ptsToWords64] at h
  simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  simp only [List.append_assoc] at h ⊢
  exact h

private theorem uninit_merge_2 {p : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ ptsToUninit p (m + n) :=
  Entails.of_eq (ptsToUninit_add (addr := p) (m := m) (n := n) h).symm

/-- Rejoins two `dqHalf` halves of a `CliAddressOwn`, keeping the `(cap, ptr)` header words at
    `dst, dst + 8` live (needed by `B107`/`B132` drop checks), forgetting `dst + 16..32` to
    uninit, and packing the buffer + `VecU8Tail` into `RawHeapBuf`. -/
private theorem bupd_cliAddressOwn_rejoin_keep_hdr (block : BitVec 64 → Nat → SepProp)
    {dst bufPtr : BitVec 64} {cap : Nat} {name pad7 : List (BitVec 8)} {dev : BitVec 8}
    (hle : name.length ≤ cap) (hc63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hpad7 : pad7.length = 7) :
    (CliAddressOwn block dst dqHalf name dev ∗
      ptsToU64 dst dqHalf (BitVec.ofNat 64 cap) ∗
      ptsToU64 (dst + 8#64) dqHalf bufPtr ∗
      ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
      (if cap = 0 then emp else ptsTo bufPtr dqHalf name) ∗
      VecU8Tail block cap bufPtr .full name) ⊢
      |==> (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (dst + 8#64) .full bufPtr ∗
        ptsToUninit (dst + 16#64) 16 ∗ RawHeapBuf block cap bufPtr) := by
  unfold CliAddressOwn RustVecU8Own
  refine sepExists_l fun pad7' => pure_l fun ⟨_, hpad7'⟩ => ?_
  rw [sepConj_assoc, sepConj_assoc]
  refine sepExists_l fun cap' => sepExists_l fun bufPtr' => pure_l fun ⟨_, _, hc63', hne', _⟩ => ?_
  simp only [MainRun1b.dqHalf_ne_full, ↓reduceIte]
  have hCapEq : (ptsToU64 dst dqHalf (BitVec.ofNat 64 cap') ∗
      ptsToU64 dst dqHalf (BitVec.ofNat 64 cap)) ⊢
      ⌜BitVec.ofNat 64 cap' = BitVec.ofNat 64 cap⌝ ∗ ptsToU64 dst .full (BitVec.ofNat 64 cap) :=
    MainRun1b.ptsToU64_rejoin_half dst _ _
  have hPtrEq : (ptsToU64 (dst + 8#64) dqHalf bufPtr' ∗ ptsToU64 (dst + 8#64) dqHalf bufPtr) ⊢
      ⌜bufPtr' = bufPtr⌝ ∗ ptsToU64 (dst + 8#64) .full bufPtr :=
    MainRun1b.ptsToU64_rejoin_half (dst + 8#64) _ _
  have h16Eq : (ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7') ∗
      ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7)) ⊢
      ⌜leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7' =
        leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7⌝ ∗
      ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) :=
    MainRun1b.ptsTo_rejoin_half (dst + 16#64) _ _ (by simp [leBytes64, hpad7', hpad7])
  have hPackTail : (ptsToU64 (dst + 16#64) dqHalf (BitVec.ofNat 64 name.length) ∗
      ptsToU8 (dst + 24#64) dqHalf dev ∗ ptsTo (dst + 25#64) dqHalf pad7') =
      ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7') := by
    rw [AtomSep.ptsTo_split3 (by simp [leBytes64, hpad7'])]
    have hL8 : (leBytes64 (BitVec.ofNat 64 name.length)).length = 8 := rfl
    rw [hL8]
    simp only [ptsToU64, ptsToU8, List.length_singleton, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 dst dqHalf (BitVec.ofNat 64 cap') ∗ ptsToU64 dst dqHalf (BitVec.ofNat 64 cap)) ∗
      (ptsToU64 (dst + 8#64) dqHalf bufPtr' ∗ ptsToU64 (dst + 8#64) dqHalf bufPtr) ∗
      ((ptsToU64 (dst + 16#64) dqHalf (BitVec.ofNat 64 name.length) ∗
        ptsToU8 (dst + 24#64) dqHalf dev ∗ ptsTo (dst + 25#64) dqHalf pad7') ∗
        ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7)) ∗
      ((if cap' = 0 then emp else ptsTo bufPtr' dqHalf name ∗ emp) ∗
        (if cap = 0 then emp else ptsTo bufPtr dqHalf name) ∗
        VecU8Tail block cap bufPtr .full name)) ?_
  rw [hPackTail]
  refine Entails.trans (sepConj_mono hCapEq (sepConj_mono hPtrEq (sepConj_mono h16Eq Entails.rfl))) ?_
  refine pure_l fun hCapBv => ?_
  refine Entails.trans (by sep_perm : _ ⊢ (⌜bufPtr' = bufPtr⌝ ∗ ptsToU64 (dst + 8#64) .full bufPtr) ∗ _) ?_
  refine pure_l fun hPtrEq' => ?_
  have hCapNat : cap' = cap := by
    have h1 := congrArg BitVec.toNat hCapBv
    simp only [BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    exact h1
  subst cap' bufPtr'
  have hFgt16 : ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ⊢
      |==> ptsToUninit (dst + 16#64) 16 :=
    bupd_forget_bytes (n := 16) _ _ (by simp [leBytes64, hpad7])
  have hBufRaw : ((if cap = 0 then emp else ptsTo bufPtr dqHalf name ∗ emp) ∗
      (if cap = 0 then emp else ptsTo bufPtr dqHalf name) ∗
      VecU8Tail block cap bufPtr .full name) ⊢ |==> RawHeapBuf block cap bufPtr := by
    by_cases hC0 : cap = 0
    · subst hC0
      have hNil : name = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hNil
      simp only [↓reduceIte, AtomSep.emp_sepConj]
      have hV := bupd_vecTail_to_raw block 0 bufPtr [] (by omega) hne
      simpa [AtomSep.ptsTo_nil, AtomSep.emp_sepConj] using hV
    · simp only [hC0, ↓reduceIte, AtomSep.sepConj_emp]
      have hRe := MainRun1b.ptsTo_rejoin_half bufPtr name name rfl
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo bufPtr dqHalf name ∗ ptsTo bufPtr dqHalf name) ∗ VecU8Tail block cap bufPtr .full name) ?_
      refine Entails.trans (sepConj_mono_left _ hRe) ?_
      refine pure_l fun _ => bupd_vecTail_to_raw block cap bufPtr name hle hne
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7' =
          leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7⌝ ∗
      ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
      ((if cap = 0 then emp else ptsTo bufPtr dqHalf name ∗ emp) ∗
        (if cap = 0 then emp else ptsTo bufPtr dqHalf name) ∗
        VecU8Tail block cap bufPtr .full name) ∗
      ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (sepConj_mono hFgt16 (sepConj_mono_left _ hBufRaw)) ?_
  refine bupd_elim_l (Entails.trans (by sep_perm : _ ⊢ |==> RawHeapBuf block cap bufPtr ∗ _)
    (bupd_elim_l (Entails.trans (by sep_perm) (bupd_intro _))))

/-! ## 2. Abstract Shuffle Helpers (`B67 -> B79 -> B101` & `B78 -> B79 -> B80`) -/

/-- Abstract `B67 -> B79 -> B101 (pre-call)`: shuffles a 120-byte `SignalMessage` from
    `ab 0 + 9136..9184` (`q0..q2`) and `ab 0 + 1288..1352` (`q3..q6`) via `ab 0 + 1120..1232`
    back into `ab 0 + 1232..1352`, forgets the scratch regions, and hands control to `B101`'s
    `Op.call 39 16` (`decrypt_signal`). -/
private theorem run_b67_to_b101_call_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (w0 storesPtr sretPtr lCapW lPtr : BitVec 64)
    (q0 q1 q2 q3 q4 q5 q6 : BitVec 128) (F : SepProp)
    (hCall :
      (ptsToU64 (ab 0 + 1232#64) .full w0 ∗
        ptsTo (ab 0 + 1240#64) .full (leBytes128 q0) ∗
        ptsTo (ab 0 + 1256#64) .full (leBytes128 q1) ∗
        ptsTo (ab 0 + 1272#64) .full (leBytes128 q2) ∗
        ptsTo (ab 0 + 1288#64) .full (leBytes128 q3) ∗
        ptsTo (ab 0 + 1304#64) .full (leBytes128 q4) ∗
        ptsTo (ab 0 + 1320#64) .full (leBytes128 q5) ∗
        ptsTo (ab 0 + 1336#64) .full (leBytes128 q6) ∗
        ptsToUninit (ab 0 + 1120#64) 112 ∗
        ptsToUninit (ab 0 + 9136#64) 48 ∗ F) ⊢
        runWpOps (onExit := onExit) pl ctx maxCallee ab
          [ProofLib.V4.Op.call 39 16 [12, 11, 10, 8, 34, 6, 26, 17],
           ProofLib.V4.Op.pure (.allocaAddr 0 1232) [],
           ProofLib.V4.Op.call 40 7 [0]]
          [Val.int .w64 (ab 0 + 1336#64), Val.int .w64 104#64,
           Val.int .w64 (ab 0 + 1320#64), Val.int .w64 88#64,
           Val.int .w64 (ab 0 + 1272#64), Val.int .w64 40#64,
           Val.int .w64 storesPtr, Val.int .w64 0#64,
           Val.int .w64 (storesPtr + 240#64), Val.int .w64 240#64,
           Val.int .w64 (ab 0 + 608#64), Val.int .w64 (ab 0 + 544#64),
           Val.int .w64 (ab 0 + 1232#64), Val.v128 q6, Val.int .w64 (ab 0 + 1168#64),
           Val.int .w64 (ab 0 + 1304#64), Val.int .w64 72#64, Val.int .w64 (ab 0 + 800#64),
           Val.v128 q5, Val.int .w64 (ab 0 + 1152#64),
           Val.int .w64 (ab 0 + 1288#64), Val.int .w64 56#64,
           Val.v128 q4, Val.int .w64 (ab 0 + 1136#64),
           Val.int .w64 (ab 0 + 1256#64), Val.int .w64 24#64,
           Val.int .w64 (runSymAddr pl 23),
           Val.v128 q3, Val.int .w64 (ab 0 + 1120#64),
           Val.int .w64 (ab 0 + 1240#64), Val.int .w64 8#64,
           Val.int .w64 (ab 0 + 1232#64),
           Val.v128 q2, Val.int .w64 (ab 0 + 1216#64),
           Val.int .w64 (runSymAddr pl 22),
           Val.v128 q1, Val.int .w64 (ab 0 + 1200#64),
           Val.v128 q0, Val.int .w64 (ab 0 + 1184#64),
           Val.int .w64 lPtr, Val.int .w64 (ab 0 + 1232#64), Val.int .w64 lCapW,
           Val.int .w64 sretPtr, Val.int .w64 storesPtr, Val.int .w64 w0]
          (fun env' => ProofLib.V4.wpTerm (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab)
            .erased (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) 101
            (ProofLib.V4.wpBlockTerm (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab)
              .erased (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) {}
              cliRunFnSplit ab retPost tailPost (fun o _ => onExit o))
            retPost tailPost (ProofLib.V4.Term.br 102 [44, 43, 42, 41, 40]) env')) :
    (ptsTo (ab 0 + 9136#64) .full (leBytes128 q0) ∗
      ptsTo (ab 0 + 9152#64) .full (leBytes128 q1) ∗
      ptsTo (ab 0 + 9168#64) .full (leBytes128 q2) ∗
      ptsToUninit (ab 0 + 1120#64) 112 ∗
      ptsToUninit (ab 0 + 1232#64) 56 ∗
      ptsTo (ab 0 + 1288#64) .full (leBytes128 q3) ∗
      ptsTo (ab 0 + 1304#64) .full (leBytes128 q4) ∗
      ptsTo (ab 0 + 1320#64) .full (leBytes128 q5) ∗
      ptsTo (ab 0 + 1336#64) .full (leBytes128 q6) ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 67
        [Val.int .w64 w0, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 lCapW, Val.int .w64 (ab 0 + 1232#64), Val.int .w64 lPtr] := by
  dsimp only [runWpBlock]
  rw [ptsToUninit_add (addr := ab 0 + 1120#64) (m := 16) (n := 96) (by decide),
      ptsToUninit_add (addr := (ab 0 + 1120#64) + 16#64) (m := 16) (n := 80) (by decide),
      ptsToUninit_add (addr := ((ab 0 + 1120#64) + 16#64) + 16#64) (m := 16) (n := 64) (by decide),
      ptsToUninit_add (addr := (((ab 0 + 1120#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 48) (by decide),
      ptsToUninit_add (addr := ((((ab 0 + 1120#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (addr := (((((ab 0 + 1120#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 16) (by decide)]
  rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 48) (by decide),
      ptsToUninit_add (addr := (ab 0 + 1232#64) + 8#64) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (addr := ((ab 0 + 1232#64) + 8#64) + 16#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- B67
  prog_enter; prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE]
  -- B79 (flag = -1#64 -> branch to B101)
  prog_enter; v5_ipm_do (repeat prog_pure)
  dsimp only [wpOps]; prog_term
  rw [show ((18446744073709551615#64 + 1#64) == 0#64) = true by decide]
  simp only [↓reduceIte]
  -- B101 up to Op.call 39 16 (first 47 ops!)
  prog_enter
  prog_steps 47
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
  -- Forget `ab 0 + 9136..9184` (48B) and `ab 0 + 1120..1232` (112B) using `ElimBupd` of `Op.call 39 16`.
  have hFgt9136 := bupd_forget_uninit_block_16s (ab 0 + 9136#64) [q0, q1, q2] (by simp)
  have hFgt1120 := bupd_forget_uninit_block_16s (ab 0 + 1120#64) [q3, q4, q5, q6, q0, q1, q2] (by simp)
  simp only [ptsTo16s, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.reduceAdd, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp] at hFgt9136 hFgt1120
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsTo (ab 0 + 9136#64) .full (leBytes128 q0) ∗
          ptsTo (ab 0 + 9152#64) .full (leBytes128 q1) ∗
          ptsTo (ab 0 + 9168#64) .full (leBytes128 q2)) ∗
        (ptsTo (ab 0 + 1120#64) .full (leBytes128 q3) ∗
          ptsTo (ab 0 + 1136#64) .full (leBytes128 q4) ∗
          ptsTo (ab 0 + 1152#64) .full (leBytes128 q5) ∗
          ptsTo (ab 0 + 1168#64) .full (leBytes128 q6) ∗
          ptsTo (ab 0 + 1184#64) .full (leBytes128 q0) ∗
          ptsTo (ab 0 + 1200#64) .full (leBytes128 q1) ∗
          ptsTo (ab 0 + 1216#64) .full (leBytes128 q2))) ∗
      (ptsToU64 (ab 0 + 1232#64) .full w0 ∗
        ptsTo (ab 0 + 1240#64) .full (leBytes128 q0) ∗
        ptsTo (ab 0 + 1256#64) .full (leBytes128 q1) ∗
        ptsTo (ab 0 + 1272#64) .full (leBytes128 q2) ∗
        ptsTo (ab 0 + 1288#64) .full (leBytes128 q3) ∗
        ptsTo (ab 0 + 1304#64) .full (leBytes128 q4) ∗
        ptsTo (ab 0 + 1320#64) .full (leBytes128 q5) ∗
        ptsTo (ab 0 + 1336#64) .full (leBytes128 q6) ∗ F)) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono hFgt9136 hFgt1120)) ?_
  refine @bupd_elim_2 _ _ _ _ (MainRun1a.run_wpOps_elimBupd_call (by decide)) ?_
  exact Entails.trans (by sep_perm) hCall

set_option maxHeartbeats 2000000 in
/-- Abstract `B78 -> B79 -> B80`: executes `B78` (re-chunking `6000..6200` mid-block) and `B79`,
    forgets `672..712`, `1288..1480`, and `5968..6200`, and enters `B80` with minimal conjuncts! -/
private theorem run_b78_to_b80_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (storesPtr sretPtr lCapW lPtr : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
     w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 : BitVec 64) (F : SepProp)
    (hw0NotNeg1 : (w0 + 1#64 == 0#64) = false)
    (hB80 :
      (ptsTo (ab 0 + 992#64) .full (leBytes128 (w17 ++ w16)) ∗
        ptsTo (ab 0 + 1008#64) .full (leBytes128 (w19 ++ w18)) ∗
        ptsTo (ab 0 + 1024#64) .full (leBytes128 (w21 ++ w20)) ∗
        ptsTo (ab 0 + 1040#64) .full (leBytes128 (w23 ++ w22)) ∗
        ptsTo (ab 0 + 1056#64) .full (leBytes128 (w25 ++ w24)) ∗
        ptsTo (ab 0 + 1072#64) .full (leBytes128 (w27 ++ w26)) ∗
        ptsTo (ab 0 + 1088#64) .full (leBytes128 (w29 ++ w28)) ∗
        ptsToU64 (ab 0 + 1104#64) .full w30 ∗
        ptsToUninit (ab 0 + 1112#64) 8 ∗
        ptsTo (ab 0 + 1120#64) .full (leBytes128 (w9 ++ w8)) ∗
        ptsTo (ab 0 + 1136#64) .full (leBytes128 (w11 ++ w10)) ∗
        ptsTo (ab 0 + 1152#64) .full (leBytes128 (w13 ++ w12)) ∗
        ptsTo (ab 0 + 1168#64) .full (leBytes128 (w15 ++ w14)) ∗
        ptsTo (ab 0 + 1184#64) .full (leBytes128 (w3 ++ w2)) ∗
        ptsTo (ab 0 + 1200#64) .full (leBytes128 (w5 ++ w4)) ∗
        ptsTo (ab 0 + 1216#64) .full (leBytes128 (w7 ++ w6)) ∗
        ptsToUninit (ab 0 + 672#64) 40 ∗
        ptsToUninit (ab 0 + 1288#64) 192 ∗
        ptsToUninit (ab 0 + 5968#64) 232 ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 80
          [Val.int .w64 w1, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
           Val.int .w64 lCapW, Val.int .w64 (ab 0 + 1232#64), Val.int .w64 w0, Val.int .w64 lPtr]) :
    (ptsTo (ab 0 + 672#64) .full (leBytes128 (w3 ++ w2)) ∗
      ptsTo (ab 0 + 688#64) .full (leBytes128 (w5 ++ w4)) ∗
      ptsToU64 (ab 0 + 704#64) .full w6 ∗
      ptsToUninit (ab 0 + 992#64) 240 ∗
      ptsTo (ab 0 + 1288#64) .full (leBytes128 (w8 ++ w7)) ∗
      ptsTo (ab 0 + 1304#64) .full (leBytes128 (w10 ++ w9)) ∗
      ptsTo (ab 0 + 1320#64) .full (leBytes128 (w12 ++ w11)) ∗
      ptsTo (ab 0 + 1336#64) .full (leBytes128 (w14 ++ w13)) ∗
      ptsTo (ab 0 + 1352#64) .full (leBytes128 (w16 ++ w15)) ∗
      ptsTo (ab 0 + 1368#64) .full (leBytes128 (w18 ++ w17)) ∗
      ptsTo (ab 0 + 1384#64) .full (leBytes128 (w20 ++ w19)) ∗
      ptsTo (ab 0 + 1400#64) .full (leBytes128 (w22 ++ w21)) ∗
      ptsTo (ab 0 + 1416#64) .full (leBytes128 (w24 ++ w23)) ∗
      ptsTo (ab 0 + 1432#64) .full (leBytes128 (w26 ++ w25)) ∗
      ptsTo (ab 0 + 1448#64) .full (leBytes128 (w28 ++ w27)) ∗
      ptsTo (ab 0 + 1464#64) .full (leBytes128 (w30 ++ w29)) ∗
      ptsToUninit (ab 0 + 5968#64) 232 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 78
        [Val.int .w64 w1, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 lCapW, Val.int .w64 (ab 0 + 1232#64), Val.int .w64 (ab 0 + 5968#64),
         Val.int .w64 w0, Val.int .w64 lPtr] := by
  dsimp only [runWpBlock]
  rw [ptsToUninit_add (addr := ab 0 + 5968#64) (m := 16) (n := 216) (by decide),
      ptsToUninit_add (addr := (ab 0 + 5968#64) + 16#64) (m := 16) (n := 200) (by decide),
      ptsToUninit_add (addr := ((ab 0 + 5968#64) + 16#64) + 16#64) (m := 8) (n := 192) (by decide),
      ptsToUninit_add (addr := (((ab 0 + 5968#64) + 16#64) + 16#64) + 8#64) (m := 16) (n := 176) (by decide),
      ptsToUninit_add (addr := ((((ab 0 + 5968#64) + 16#64) + 16#64) + 8#64) + 16#64) (m := 16) (n := 160) (by decide),
      ptsToUninit_add (addr := (((((ab 0 + 5968#64) + 16#64) + 16#64) + 8#64) + 16#64) + 16#64) (m := 16) (n := 144) (by decide),
      ptsToUninit_add (addr := ((((((ab 0 + 5968#64) + 16#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 128) (by decide),
      ptsToUninit_add (addr := (((((((ab 0 + 5968#64) + 16#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 112) (by decide),
      ptsToUninit_add (addr := ((((((((ab 0 + 5968#64) + 16#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 96) (by decide),
      ptsToUninit_add (addr := (((((((((ab 0 + 5968#64) + 16#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 80) (by decide),
      ptsToUninit_add (addr := ((((((((((ab 0 + 5968#64) + 16#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 64) (by decide),
      ptsToUninit_add (addr := (((((((((((ab 0 + 5968#64) + 16#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 48) (by decide),
      ptsToUninit_add (addr := ((((((((((((ab 0 + 5968#64) + 16#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (addr := (((((((((((((ab 0 + 5968#64) + 16#64) + 16#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter
  prog_steps 81
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
  have hRC := ptsTo_rechunk_200 (ab 0 + 6000#64)
    w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRC
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 6000#64) .full w6 ∗
        ptsTo (ab 0 + 6008#64) .full (leBytes128 (w8 ++ w7)) ∗
        ptsTo (ab 0 + 6024#64) .full (leBytes128 (w10 ++ w9)) ∗
        ptsTo (ab 0 + 6040#64) .full (leBytes128 (w12 ++ w11)) ∗
        ptsTo (ab 0 + 6056#64) .full (leBytes128 (w14 ++ w13)) ∗
        ptsTo (ab 0 + 6072#64) .full (leBytes128 (w16 ++ w15)) ∗
        ptsTo (ab 0 + 6088#64) .full (leBytes128 (w18 ++ w17)) ∗
        ptsTo (ab 0 + 6104#64) .full (leBytes128 (w20 ++ w19)) ∗
        ptsTo (ab 0 + 6120#64) .full (leBytes128 (w22 ++ w21)) ∗
        ptsTo (ab 0 + 6136#64) .full (leBytes128 (w24 ++ w23)) ∗
        ptsTo (ab 0 + 6152#64) .full (leBytes128 (w26 ++ w25)) ∗
        ptsTo (ab 0 + 6168#64) .full (leBytes128 (w28 ++ w27)) ∗
        ptsTo (ab 0 + 6184#64) .full (leBytes128 (w30 ++ w29))) ∗ _) ?_
  rw [hRC]
  rw [ptsToUninit_add (addr := ab 0 + 992#64) (m := 16) (n := 224) (by decide),
      ptsToUninit_add (addr := (ab 0 + 992#64) + 16#64) (m := 16) (n := 208) (by decide),
      ptsToUninit_add (addr := ((ab 0 + 992#64) + 16#64) + 16#64) (m := 16) (n := 192) (by decide),
      ptsToUninit_add (addr := (((ab 0 + 992#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 176) (by decide),
      ptsToUninit_add (addr := ((((ab 0 + 992#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 160) (by decide),
      ptsToUninit_add (addr := (((((ab 0 + 992#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 144) (by decide),
      ptsToUninit_add (addr := ((((((ab 0 + 992#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 128) (by decide),
      ptsToUninit_add (addr := (((((((ab 0 + 992#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 8) (n := 120) (by decide),
      ptsToUninit_add (addr := ((((((((ab 0 + 992#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 8#64) (m := 8) (n := 112) (by decide),
      ptsToUninit_add (addr := (((((((((ab 0 + 992#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 8#64) + 8#64) (m := 16) (n := 96) (by decide),
      ptsToUninit_add (addr := ((((((((((ab 0 + 992#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 8#64) + 8#64) + 16#64) (m := 16) (n := 80) (by decide),
      ptsToUninit_add (addr := (((((((((((ab 0 + 992#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 8#64) + 8#64) + 16#64) + 16#64) (m := 16) (n := 64) (by decide),
      ptsToUninit_add (addr := ((((((((((((ab 0 + 992#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 8#64) + 8#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 48) (by decide),
      ptsToUninit_add (addr := (((((((((((((ab 0 + 992#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 8#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (addr := ((((((((((((((ab 0 + 992#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 8#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
  -- B79: `w0 + 1 == 0` is false -> B80!
  prog_enter; v5_ipm_do (repeat prog_pure)
  dsimp only [wpOps]; prog_term
  simp only [hw0NotNeg1, Bool.false_eq_true, ↓reduceIte]
  -- Forget `672..712` (40B), `1288..1480` (192B), and `5968..6200` (232B) BEFORE entering B80!
  have hFgt672 : (ptsTo (ab 0 + 672#64) .full (leBytes128 (w3 ++ w2)) ∗
      ptsTo (ab 0 + 688#64) .full (leBytes128 (w5 ++ w4)) ∗
      ptsToU64 (ab 0 + 704#64) .full w6) ⊢ |==> ptsToUninit (ab 0 + 672#64) 40 := by
    have hA := bupd_forget_uninit_block_16s (ab 0 + 672#64) [w3 ++ w2, w5 ++ w4] (by simp)
    simp only [ptsTo16s, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.reduceAdd, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp] at hA
    have hB := bupd_forget_u64 (ab 0 + 704#64) w6
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (ab 0 + 672#64) .full (leBytes128 (w3 ++ w2)) ∗
          ptsTo (ab 0 + 688#64) .full (leBytes128 (w5 ++ w4))) ∗
        ptsToU64 (ab 0 + 704#64) .full w6) ?_
    refine Entails.trans (sepConj_mono hA hB) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    have hM := uninit_merge_2 (p := ab 0 + 672#64) (m := 32) (n := 8) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM; exact hM
  have hFgt1288 := bupd_forget_uninit_block_16s (ab 0 + 1288#64)
    [w8 ++ w7, w10 ++ w9, w12 ++ w11, w14 ++ w13, w16 ++ w15, w18 ++ w17,
     w20 ++ w19, w22 ++ w21, w24 ++ w23, w26 ++ w25, w28 ++ w27, w30 ++ w29] (by simp)
  simp only [ptsTo16s, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.reduceAdd, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp] at hFgt1288
  have hFgt5968 : (ptsTo (ab 0 + 5968#64) .full (leBytes128 (w3 ++ w2)) ∗
      ptsTo (ab 0 + 5984#64) .full (leBytes128 (w5 ++ w4)) ∗
      ptsTo (ab 0 + 6000#64) .full (leBytes128 (w7 ++ w6)) ∗
      ptsTo (ab 0 + 6016#64) .full (leBytes128 (w9 ++ w8)) ∗
      ptsTo (ab 0 + 6032#64) .full (leBytes128 (w11 ++ w10)) ∗
      ptsTo (ab 0 + 6048#64) .full (leBytes128 (w13 ++ w12)) ∗
      ptsTo (ab 0 + 6064#64) .full (leBytes128 (w15 ++ w14)) ∗
      ptsTo (ab 0 + 6080#64) .full (leBytes128 (w17 ++ w16)) ∗
      ptsTo (ab 0 + 6096#64) .full (leBytes128 (w19 ++ w18)) ∗
      ptsTo (ab 0 + 6112#64) .full (leBytes128 (w21 ++ w20)) ∗
      ptsTo (ab 0 + 6128#64) .full (leBytes128 (w23 ++ w22)) ∗
      ptsTo (ab 0 + 6144#64) .full (leBytes128 (w25 ++ w24)) ∗
      ptsTo (ab 0 + 6160#64) .full (leBytes128 (w27 ++ w26)) ∗
      ptsTo (ab 0 + 6176#64) .full (leBytes128 (w29 ++ w28)) ∗
      ptsToU64 (ab 0 + 6192#64) .full w30) ⊢ |==> ptsToUninit (ab 0 + 5968#64) 232 := by
    have hA := bupd_forget_uninit_block_16s (ab 0 + 5968#64)
      [w3 ++ w2, w5 ++ w4, w7 ++ w6, w9 ++ w8, w11 ++ w10, w13 ++ w12, w15 ++ w14,
       w17 ++ w16, w19 ++ w18, w21 ++ w20, w23 ++ w22, w25 ++ w24, w27 ++ w26, w29 ++ w28] (by simp)
    have hB := bupd_forget_u64 (ab 0 + 6192#64) w30
    simp only [ptsTo16s, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.reduceAdd, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp] at hA
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (ab 0 + 5968#64) .full (leBytes128 (w3 ++ w2)) ∗
          ptsTo (ab 0 + 5984#64) .full (leBytes128 (w5 ++ w4)) ∗
          ptsTo (ab 0 + 6000#64) .full (leBytes128 (w7 ++ w6)) ∗
          ptsTo (ab 0 + 6016#64) .full (leBytes128 (w9 ++ w8)) ∗
          ptsTo (ab 0 + 6032#64) .full (leBytes128 (w11 ++ w10)) ∗
          ptsTo (ab 0 + 6048#64) .full (leBytes128 (w13 ++ w12)) ∗
          ptsTo (ab 0 + 6064#64) .full (leBytes128 (w15 ++ w14)) ∗
          ptsTo (ab 0 + 6080#64) .full (leBytes128 (w17 ++ w16)) ∗
          ptsTo (ab 0 + 6096#64) .full (leBytes128 (w19 ++ w18)) ∗
          ptsTo (ab 0 + 6112#64) .full (leBytes128 (w21 ++ w20)) ∗
          ptsTo (ab 0 + 6128#64) .full (leBytes128 (w23 ++ w22)) ∗
          ptsTo (ab 0 + 6144#64) .full (leBytes128 (w25 ++ w24)) ∗
          ptsTo (ab 0 + 6160#64) .full (leBytes128 (w27 ++ w26)) ∗
          ptsTo (ab 0 + 6176#64) .full (leBytes128 (w29 ++ w28))) ∗
        ptsToU64 (ab 0 + 6192#64) .full w30) ?_
    refine Entails.trans (sepConj_mono hA hB) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    have hM := uninit_merge_2 (p := ab 0 + 5968#64) (m := 224) (n := 8) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM; exact hM
  have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost) 80 (by decide)
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsTo (ab 0 + 672#64) .full (leBytes128 (w3 ++ w2)) ∗
          ptsTo (ab 0 + 688#64) .full (leBytes128 (w5 ++ w4)) ∗
          ptsToU64 (ab 0 + 704#64) .full w6) ∗
        (ptsTo (ab 0 + 1288#64) .full (leBytes128 (w8 ++ w7)) ∗
          ptsTo (ab 0 + 1304#64) .full (leBytes128 (w10 ++ w9)) ∗
          ptsTo (ab 0 + 1320#64) .full (leBytes128 (w12 ++ w11)) ∗
          ptsTo (ab 0 + 1336#64) .full (leBytes128 (w14 ++ w13)) ∗
          ptsTo (ab 0 + 1352#64) .full (leBytes128 (w16 ++ w15)) ∗
          ptsTo (ab 0 + 1368#64) .full (leBytes128 (w18 ++ w17)) ∗
          ptsTo (ab 0 + 1384#64) .full (leBytes128 (w20 ++ w19)) ∗
          ptsTo (ab 0 + 1400#64) .full (leBytes128 (w22 ++ w21)) ∗
          ptsTo (ab 0 + 1416#64) .full (leBytes128 (w24 ++ w23)) ∗
          ptsTo (ab 0 + 1432#64) .full (leBytes128 (w26 ++ w25)) ∗
          ptsTo (ab 0 + 1448#64) .full (leBytes128 (w28 ++ w27)) ∗
          ptsTo (ab 0 + 1464#64) .full (leBytes128 (w30 ++ w29))) ∗
        (ptsTo (ab 0 + 5968#64) .full (leBytes128 (w3 ++ w2)) ∗
          ptsTo (ab 0 + 5984#64) .full (leBytes128 (w5 ++ w4)) ∗
          ptsTo (ab 0 + 6000#64) .full (leBytes128 (w7 ++ w6)) ∗
          ptsTo (ab 0 + 6016#64) .full (leBytes128 (w9 ++ w8)) ∗
          ptsTo (ab 0 + 6032#64) .full (leBytes128 (w11 ++ w10)) ∗
          ptsTo (ab 0 + 6048#64) .full (leBytes128 (w13 ++ w12)) ∗
          ptsTo (ab 0 + 6064#64) .full (leBytes128 (w15 ++ w14)) ∗
          ptsTo (ab 0 + 6080#64) .full (leBytes128 (w17 ++ w16)) ∗
          ptsTo (ab 0 + 6096#64) .full (leBytes128 (w19 ++ w18)) ∗
          ptsTo (ab 0 + 6112#64) .full (leBytes128 (w21 ++ w20)) ∗
          ptsTo (ab 0 + 6128#64) .full (leBytes128 (w23 ++ w22)) ∗
          ptsTo (ab 0 + 6144#64) .full (leBytes128 (w25 ++ w24)) ∗
          ptsTo (ab 0 + 6160#64) .full (leBytes128 (w27 ++ w26)) ∗
          ptsTo (ab 0 + 6176#64) .full (leBytes128 (w29 ++ w28)) ∗
          ptsToU64 (ab 0 + 6192#64) .full w30)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono hFgt672 (sepConj_mono hFgt1288 hFgt5968)))
    (bupd_elim_3 ?_)
  exact Entails.trans (by sep_perm) hB80

set_option maxHeartbeats 2000000 in
/-- Abstract `B80 (pre-call)`: copies `ab 0 + 992..1232` back into `ab 0 + 1232..1480`
    (`ptsTo_248_b80_layout`), writes the 40-byte stack arguments to `ab 0 + 0..40`, forgets
    `ab 0 + 992..1232`, and hands control to `Op.call 36 14`. -/
private theorem run_b80_precall_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (storesPtr sretPtr lCapW lPtr : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
     w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 : BitVec 64) (F : SepProp)
    (hCall :
      (ptsTo (ab 0 + 1232#64) .full
          ([w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
            w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30].flatMap leBytes64) ∗
        ptsTo (ab 0) .full
          (leBytes64 (runSymAddr pl 34) ++ leBytes64 (storesPtr + 80#64) ++
           leBytes64 (runSymAddr pl 35) ++ leBytes64 (storesPtr + 120#64) ++
           leBytes64 (runSymAddr pl 33)) ∗
        ptsToUninit (ab 0 + 992#64) 240 ∗ F) ⊢
        runWpOps (onExit := onExit) pl ctx maxCallee ab
          [ProofLib.V4.Op.call 36 14 [34, 30, 26, 21, 55, 6, 43, 16, 8],
           ProofLib.V4.Op.pure (.allocaAddr 0 1232) [],
           ProofLib.V4.Op.call 37 7 [0]]
          [Val.int .w64 (ab 0),
           Val.int .w64 (ab 0 + 1424#64), Val.int .w64 (ab 0 + 1440#64),
           Val.int .w64 (ab 0 + 1456#64), Val.int .w64 (ab 0 + 1344#64),
           Val.int .w64 (ab 0 + 1392#64),
           Val.int .w64 storesPtr, Val.int .w64 0#64, Val.int .w64 (ab 0 + 800#64),
           Val.int .w64 (ab 0 + 16#64), Val.int .w64 8#64, Val.int .w64 (ab 0 + 8#64),
           Val.int .w64 (runSymAddr pl 35),
           Val.int .w64 (ab 0 + 32#64), Val.int .w64 8#64, Val.int .w64 (ab 0 + 24#64),
           Val.int .w64 (storesPtr + 200#64), Val.int .w64 200#64,
           Val.int .w64 (storesPtr + 80#64), Val.int .w64 80#64,
           Val.int .w64 (ab 0 + 1472#64),
           Val.int .w64 (storesPtr + 240#64), Val.int .w64 240#64,
           Val.v128 (w29 ++ w28), Val.int .w64 (ab 0 + 1088#64),
           Val.int .w64 (ab 0 + 1360#64), Val.int .w64 (ab 0 + 608#64),
           Val.v128 (w25 ++ w24), Val.int .w64 (ab 0 + 1056#64),
           Val.int .w64 (ab 0 + 1328#64), Val.int .w64 (ab 0 + 544#64),
           Val.v128 (w15 ++ w14), Val.int .w64 (ab 0 + 1168#64),
           Val.int .w64 (ab 0 + 1280#64), Val.int .w64 (ab 0 + 1232#64),
           Val.v128 (w17 ++ w16), Val.int .w64 (ab 0 + 992#64),
           Val.int .w64 (ab 0 + 1376#64),
           Val.v128 (w27 ++ w26), Val.int .w64 (ab 0 + 1072#64),
           Val.int .w64 (storesPtr + 120#64), Val.int .w64 120#64,
           Val.int .w64 (ab 0 + 1232#64),
           Val.int .w64 (runSymAddr pl 23),
           Val.int .w64 w30, Val.int .w64 (ab 0 + 1104#64),
           Val.v128 (w21 ++ w20), Val.int .w64 (ab 0 + 1024#64), Val.int .w64 16#64,
           Val.v128 (w19 ++ w18), Val.int .w64 (ab 0 + 1008#64),
           Val.int .w64 (ab 0 + 1408#64),
           Val.v128 (w13 ++ w12), Val.int .w64 (ab 0 + 1152#64),
           Val.int .w64 (ab 0 + 1296#64),
           Val.int .w64 (runSymAddr pl 22),
           Val.v128 (w23 ++ w22), Val.int .w64 (ab 0 + 1040#64),
           Val.int .w64 (ab 0 + 1312#64),
           Val.v128 (w9 ++ w8), Val.int .w64 (ab 0 + 1120#64),
           Val.int .w64 (ab 0 + 1248#64),
           Val.int .w64 (runSymAddr pl 34),
           Val.v128 (w11 ++ w10), Val.int .w64 (ab 0 + 1136#64),
           Val.int .w64 (ab 0 + 1264#64),
           Val.int .w64 (ab 0 + 1240#64),
           Val.v128 (w7 ++ w6), Val.int .w64 (ab 0 + 1216#64),
           Val.int .w64 (runSymAddr pl 33),
           Val.v128 (w3 ++ w2), Val.int .w64 (ab 0 + 1184#64),
           Val.v128 (w5 ++ w4), Val.int .w64 (ab 0 + 1200#64),
           Val.int .w64 lPtr, Val.int .w64 w0, Val.int .w64 (ab 0 + 1232#64),
           Val.int .w64 lCapW, Val.int .w64 sretPtr, Val.int .w64 storesPtr, Val.int .w64 w1]
          (fun env' => ProofLib.V4.wpTerm (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab)
            .erased (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) 80
            (ProofLib.V4.wpBlockTerm (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab)
              .erased (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) {}
              cliRunFnSplit ab retPost tailPost (fun o _ => onExit o))
            retPost tailPost (ProofLib.V4.Term.br 102 [80, 79, 78, 77, 75]) env')) :
    (ptsToUninit (ab 0) 40 ∗
      ptsTo (ab 0 + 992#64) .full (leBytes128 (w17 ++ w16)) ∗
      ptsTo (ab 0 + 1008#64) .full (leBytes128 (w19 ++ w18)) ∗
      ptsTo (ab 0 + 1024#64) .full (leBytes128 (w21 ++ w20)) ∗
      ptsTo (ab 0 + 1040#64) .full (leBytes128 (w23 ++ w22)) ∗
      ptsTo (ab 0 + 1056#64) .full (leBytes128 (w25 ++ w24)) ∗
      ptsTo (ab 0 + 1072#64) .full (leBytes128 (w27 ++ w26)) ∗
      ptsTo (ab 0 + 1088#64) .full (leBytes128 (w29 ++ w28)) ∗
      ptsToU64 (ab 0 + 1104#64) .full w30 ∗
      ptsToUninit (ab 0 + 1112#64) 8 ∗
      ptsTo (ab 0 + 1120#64) .full (leBytes128 (w9 ++ w8)) ∗
      ptsTo (ab 0 + 1136#64) .full (leBytes128 (w11 ++ w10)) ∗
      ptsTo (ab 0 + 1152#64) .full (leBytes128 (w13 ++ w12)) ∗
      ptsTo (ab 0 + 1168#64) .full (leBytes128 (w15 ++ w14)) ∗
      ptsTo (ab 0 + 1184#64) .full (leBytes128 (w3 ++ w2)) ∗
      ptsTo (ab 0 + 1200#64) .full (leBytes128 (w5 ++ w4)) ∗
      ptsTo (ab 0 + 1216#64) .full (leBytes128 (w7 ++ w6)) ∗
      ptsToUninit (ab 0 + 1232#64) 248 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 80
        [Val.int .w64 w1, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 lCapW, Val.int .w64 (ab 0 + 1232#64), Val.int .w64 w0, Val.int .w64 lPtr] := by
  dsimp only [runWpBlock]
  rw [ptsToUninit_add (addr := ab 0) (m := 8) (n := 32) (by decide),
      ptsToUninit_add (addr := ab 0 + 8#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := (ab 0 + 8#64) + 8#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := ((ab 0 + 8#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
  rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 240) (by decide),
      ptsToUninit_add (addr := (ab 0 + 1232#64) + 8#64) (m := 8) (n := 232) (by decide),
      ptsToUninit_add (addr := ((ab 0 + 1232#64) + 8#64) + 8#64) (m := 16) (n := 216) (by decide),
      ptsToUninit_add (addr := (((ab 0 + 1232#64) + 8#64) + 8#64) + 16#64) (m := 16) (n := 200) (by decide),
      ptsToUninit_add (addr := ((((ab 0 + 1232#64) + 8#64) + 8#64) + 16#64) + 16#64) (m := 16) (n := 184) (by decide),
      ptsToUninit_add (addr := (((((ab 0 + 1232#64) + 8#64) + 8#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 168) (by decide),
      ptsToUninit_add (addr := ((((((ab 0 + 1232#64) + 8#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 152) (by decide),
      ptsToUninit_add (addr := (((((((ab 0 + 1232#64) + 8#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 136) (by decide),
      ptsToUninit_add (addr := ((((((((ab 0 + 1232#64) + 8#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 120) (by decide),
      ptsToUninit_add (addr := (((((((((ab 0 + 1232#64) + 8#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 104) (by decide),
      ptsToUninit_add (addr := ((((((((((ab 0 + 1232#64) + 8#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 88) (by decide),
      ptsToUninit_add (addr := (((((((((((ab 0 + 1232#64) + 8#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 72) (by decide),
      ptsToUninit_add (addr := ((((((((((((ab 0 + 1232#64) + 8#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 56) (by decide),
      ptsToUninit_add (addr := (((((((((((((ab 0 + 1232#64) + 8#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 40) (by decide),
      ptsToUninit_add (addr := ((((((((((((((ab 0 + 1232#64) + 8#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 24) (by decide),
      ptsToUninit_add (addr := (((((((((((((((ab 0 + 1232#64) + 8#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter
  prog_steps 96
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.as128]
  have hRe1232 := (ptsTo_248_b80_layout (ab 0 + 1232#64)
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
    w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRe1232
  have hRe0 := ptsTo_stackArgs_5 (ab 0)
    (runSymAddr pl 34) (storesPtr + 80#64) (runSymAddr pl 35) (storesPtr + 120#64) (runSymAddr pl 33)
  have hFgt992 : (ptsTo (ab 0 + 992#64) .full (leBytes128 (w17 ++ w16)) ∗
      ptsTo (ab 0 + 1008#64) .full (leBytes128 (w19 ++ w18)) ∗
      ptsTo (ab 0 + 1024#64) .full (leBytes128 (w21 ++ w20)) ∗
      ptsTo (ab 0 + 1040#64) .full (leBytes128 (w23 ++ w22)) ∗
      ptsTo (ab 0 + 1056#64) .full (leBytes128 (w25 ++ w24)) ∗
      ptsTo (ab 0 + 1072#64) .full (leBytes128 (w27 ++ w26)) ∗
      ptsTo (ab 0 + 1088#64) .full (leBytes128 (w29 ++ w28)) ∗
      ptsToU64 (ab 0 + 1104#64) .full w30 ∗
      ptsToUninit (ab 0 + 1112#64) 8 ∗
      ptsTo (ab 0 + 1120#64) .full (leBytes128 (w9 ++ w8)) ∗
      ptsTo (ab 0 + 1136#64) .full (leBytes128 (w11 ++ w10)) ∗
      ptsTo (ab 0 + 1152#64) .full (leBytes128 (w13 ++ w12)) ∗
      ptsTo (ab 0 + 1168#64) .full (leBytes128 (w15 ++ w14)) ∗
      ptsTo (ab 0 + 1184#64) .full (leBytes128 (w3 ++ w2)) ∗
      ptsTo (ab 0 + 1200#64) .full (leBytes128 (w5 ++ w4)) ∗
      ptsTo (ab 0 + 1216#64) .full (leBytes128 (w7 ++ w6))) ⊢ |==> ptsToUninit (ab 0 + 992#64) 240 := by
    have hA := bupd_forget_uninit_block_16s (ab 0 + 992#64)
      [w17 ++ w16, w19 ++ w18, w21 ++ w20, w23 ++ w22, w25 ++ w24, w27 ++ w26, w29 ++ w28] (by simp)
    have hB := bupd_forget_u64 (ab 0 + 1104#64) w30
    have hC := bupd_forget_uninit_block_16s (ab 0 + 1120#64)
      [w9 ++ w8, w11 ++ w10, w13 ++ w12, w15 ++ w14, w3 ++ w2, w5 ++ w4, w7 ++ w6] (by simp)
    simp only [ptsTo16s, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.reduceAdd, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp] at hA hC
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (ab 0 + 992#64) .full (leBytes128 (w17 ++ w16)) ∗
          ptsTo (ab 0 + 1008#64) .full (leBytes128 (w19 ++ w18)) ∗
          ptsTo (ab 0 + 1024#64) .full (leBytes128 (w21 ++ w20)) ∗
          ptsTo (ab 0 + 1040#64) .full (leBytes128 (w23 ++ w22)) ∗
          ptsTo (ab 0 + 1056#64) .full (leBytes128 (w25 ++ w24)) ∗
          ptsTo (ab 0 + 1072#64) .full (leBytes128 (w27 ++ w26)) ∗
          ptsTo (ab 0 + 1088#64) .full (leBytes128 (w29 ++ w28))) ∗
        ptsToU64 (ab 0 + 1104#64) .full w30 ∗
        (ptsTo (ab 0 + 1120#64) .full (leBytes128 (w9 ++ w8)) ∗
          ptsTo (ab 0 + 1136#64) .full (leBytes128 (w11 ++ w10)) ∗
          ptsTo (ab 0 + 1152#64) .full (leBytes128 (w13 ++ w12)) ∗
          ptsTo (ab 0 + 1168#64) .full (leBytes128 (w15 ++ w14)) ∗
          ptsTo (ab 0 + 1184#64) .full (leBytes128 (w3 ++ w2)) ∗
          ptsTo (ab 0 + 1200#64) .full (leBytes128 (w5 ++ w4)) ∗
          ptsTo (ab 0 + 1216#64) .full (leBytes128 (w7 ++ w6))) ∗
        ptsToUninit (ab 0 + 1112#64) 8) ?_
    refine Entails.trans (sepConj_mono hA (sepConj_mono hB (sepConj_mono_left _ hC))) ?_
    refine bupd_elim_l (Entails.trans (by sep_perm : _ ⊢ |==> ptsToUninit (ab 0 + 1104#64) 8 ∗ _) (bupd_elim_l
      (Entails.trans (by sep_perm : _ ⊢ |==> ptsToUninit (ab 0 + 1120#64) 112 ∗ _) (bupd_elim_l ?_))))
    refine Entails.trans ?_ (bupd_intro _)
    have hM1 := uninit_merge_2 (p := ab 0 + 992#64) (m := 112) (n := 8) (by decide)
    have hM2 := uninit_merge_2 (p := ab 0 + 992#64) (m := 120) (n := 8) (by decide)
    have hM3 := uninit_merge_2 (p := ab 0 + 992#64) (m := 128) (n := 112) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM1 hM2 hM3
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 992#64) 112 ∗ ptsToUninit (ab 0 + 1104#64) 8) ∗
        ptsToUninit (ab 0 + 1112#64) 8 ∗ ptsToUninit (ab 0 + 1120#64) 112) ?_
    refine Entails.trans (sepConj_mono_left _ hM1) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 992#64) 120 ∗ ptsToUninit (ab 0 + 1112#64) 8) ∗
        ptsToUninit (ab 0 + 1120#64) 112) ?_
    exact Entails.trans (sepConj_mono_left _ hM2) hM3
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0 + 992#64) .full (leBytes128 (w17 ++ w16)) ∗
          ptsTo (ab 0 + 1008#64) .full (leBytes128 (w19 ++ w18)) ∗
          ptsTo (ab 0 + 1024#64) .full (leBytes128 (w21 ++ w20)) ∗
          ptsTo (ab 0 + 1040#64) .full (leBytes128 (w23 ++ w22)) ∗
          ptsTo (ab 0 + 1056#64) .full (leBytes128 (w25 ++ w24)) ∗
          ptsTo (ab 0 + 1072#64) .full (leBytes128 (w27 ++ w26)) ∗
          ptsTo (ab 0 + 1088#64) .full (leBytes128 (w29 ++ w28)) ∗
          ptsToU64 (ab 0 + 1104#64) .full w30 ∗
          ptsToUninit (ab 0 + 1112#64) 8 ∗
          ptsTo (ab 0 + 1120#64) .full (leBytes128 (w9 ++ w8)) ∗
          ptsTo (ab 0 + 1136#64) .full (leBytes128 (w11 ++ w10)) ∗
          ptsTo (ab 0 + 1152#64) .full (leBytes128 (w13 ++ w12)) ∗
          ptsTo (ab 0 + 1168#64) .full (leBytes128 (w15 ++ w14)) ∗
          ptsTo (ab 0 + 1184#64) .full (leBytes128 (w3 ++ w2)) ∗
          ptsTo (ab 0 + 1200#64) .full (leBytes128 (w5 ++ w4)) ∗
          ptsTo (ab 0 + 1216#64) .full (leBytes128 (w7 ++ w6))) ∗
      (ptsToU64 (ab 0 + 1232#64) .full w0 ∗
        ptsToU64 (ab 0 + 1240#64) .full w1 ∗
        ptsTo (ab 0 + 1248#64) .full (leBytes128 (w3 ++ w2)) ∗
        ptsTo (ab 0 + 1264#64) .full (leBytes128 (w5 ++ w4)) ∗
        ptsTo (ab 0 + 1280#64) .full (leBytes128 (w7 ++ w6)) ∗
        ptsTo (ab 0 + 1296#64) .full (leBytes128 (w9 ++ w8)) ∗
        ptsTo (ab 0 + 1312#64) .full (leBytes128 (w11 ++ w10)) ∗
        ptsTo (ab 0 + 1328#64) .full (leBytes128 (w13 ++ w12)) ∗
        ptsTo (ab 0 + 1344#64) .full (leBytes128 (w15 ++ w14)) ∗
        ptsTo (ab 0 + 1360#64) .full (leBytes128 (w17 ++ w16)) ∗
        ptsTo (ab 0 + 1376#64) .full (leBytes128 (w19 ++ w18)) ∗
        ptsTo (ab 0 + 1392#64) .full (leBytes128 (w21 ++ w20)) ∗
        ptsTo (ab 0 + 1408#64) .full (leBytes128 (w23 ++ w22)) ∗
        ptsTo (ab 0 + 1424#64) .full (leBytes128 (w25 ++ w24)) ∗
        ptsTo (ab 0 + 1440#64) .full (leBytes128 (w27 ++ w26)) ∗
        ptsTo (ab 0 + 1456#64) .full (leBytes128 (w29 ++ w28)) ∗
        ptsToU64 (ab 0 + 1472#64) .full w30) ∗
      (ptsToU64 (ab 0) .full (runSymAddr pl 34) ∗
        ptsToU64 (ab 0 + 8#64) .full (storesPtr + 80#64) ∗
        ptsToU64 (ab 0 + 16#64) .full (runSymAddr pl 35) ∗
        ptsToU64 (ab 0 + 24#64) .full (storesPtr + 120#64) ∗
        ptsToU64 (ab 0 + 32#64) .full (runSymAddr pl 33)) ∗ F) ?_
  refine Entails.trans (sepConj_mono_left _ hFgt992)
    (@bupd_elim_l _ _ _ (MainRun1a.run_wpOps_elimBupd_call (by decide)) ?_)
  rw [hRe1232, hRe0]
  exact Entails.trans (by sep_perm) hCall

/-- Composed `B78 -> B79 -> B80 (pre-call)` wrapper delegating to `run_b78_to_b80_ok` and
    `run_b80_precall_ok`. -/
private theorem run_b78_to_b80_call_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (storesPtr sretPtr lCapW lPtr : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
     w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 : BitVec 64) (F : SepProp)
    (hw0NotNeg1 : (w0 + 1#64 == 0#64) = false)
    (hCall :
      (ptsTo (ab 0 + 1232#64) .full
          ([w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
            w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30].flatMap leBytes64) ∗
        ptsTo (ab 0) .full
          (leBytes64 (runSymAddr pl 34) ++ leBytes64 (storesPtr + 80#64) ++
           leBytes64 (runSymAddr pl 35) ++ leBytes64 (storesPtr + 120#64) ++
           leBytes64 (runSymAddr pl 33)) ∗
        ptsToUninit (ab 0 + 672#64) 40 ∗
        ptsToUninit (ab 0 + 992#64) 240 ∗
        ptsToUninit (ab 0 + 5968#64) 232 ∗ F) ⊢
        runWpOps (onExit := onExit) pl ctx maxCallee ab
          [ProofLib.V4.Op.call 36 14 [34, 30, 26, 21, 55, 6, 43, 16, 8],
           ProofLib.V4.Op.pure (.allocaAddr 0 1232) [],
           ProofLib.V4.Op.call 37 7 [0]]
          [Val.int .w64 (ab 0),
           Val.int .w64 (ab 0 + 1424#64), Val.int .w64 (ab 0 + 1440#64),
           Val.int .w64 (ab 0 + 1456#64), Val.int .w64 (ab 0 + 1344#64),
           Val.int .w64 (ab 0 + 1392#64),
           Val.int .w64 storesPtr, Val.int .w64 0#64, Val.int .w64 (ab 0 + 800#64),
           Val.int .w64 (ab 0 + 16#64), Val.int .w64 8#64, Val.int .w64 (ab 0 + 8#64),
           Val.int .w64 (runSymAddr pl 35),
           Val.int .w64 (ab 0 + 32#64), Val.int .w64 8#64, Val.int .w64 (ab 0 + 24#64),
           Val.int .w64 (storesPtr + 200#64), Val.int .w64 200#64,
           Val.int .w64 (storesPtr + 80#64), Val.int .w64 80#64,
           Val.int .w64 (ab 0 + 1472#64),
           Val.int .w64 (storesPtr + 240#64), Val.int .w64 240#64,
           Val.v128 (w29 ++ w28), Val.int .w64 (ab 0 + 1088#64),
           Val.int .w64 (ab 0 + 1360#64), Val.int .w64 (ab 0 + 608#64),
           Val.v128 (w25 ++ w24), Val.int .w64 (ab 0 + 1056#64),
           Val.int .w64 (ab 0 + 1328#64), Val.int .w64 (ab 0 + 544#64),
           Val.v128 (w15 ++ w14), Val.int .w64 (ab 0 + 1168#64),
           Val.int .w64 (ab 0 + 1280#64), Val.int .w64 (ab 0 + 1232#64),
           Val.v128 (w17 ++ w16), Val.int .w64 (ab 0 + 992#64),
           Val.int .w64 (ab 0 + 1376#64),
           Val.v128 (w27 ++ w26), Val.int .w64 (ab 0 + 1072#64),
           Val.int .w64 (storesPtr + 120#64), Val.int .w64 120#64,
           Val.int .w64 (ab 0 + 1232#64),
           Val.int .w64 (runSymAddr pl 23),
           Val.int .w64 w30, Val.int .w64 (ab 0 + 1104#64),
           Val.v128 (w21 ++ w20), Val.int .w64 (ab 0 + 1024#64), Val.int .w64 16#64,
           Val.v128 (w19 ++ w18), Val.int .w64 (ab 0 + 1008#64),
           Val.int .w64 (ab 0 + 1408#64),
           Val.v128 (w13 ++ w12), Val.int .w64 (ab 0 + 1152#64),
           Val.int .w64 (ab 0 + 1296#64),
           Val.int .w64 (runSymAddr pl 22),
           Val.v128 (w23 ++ w22), Val.int .w64 (ab 0 + 1040#64),
           Val.int .w64 (ab 0 + 1312#64),
           Val.v128 (w9 ++ w8), Val.int .w64 (ab 0 + 1120#64),
           Val.int .w64 (ab 0 + 1248#64),
           Val.int .w64 (runSymAddr pl 34),
           Val.v128 (w11 ++ w10), Val.int .w64 (ab 0 + 1136#64),
           Val.int .w64 (ab 0 + 1264#64),
           Val.int .w64 (ab 0 + 1240#64),
           Val.v128 (w7 ++ w6), Val.int .w64 (ab 0 + 1216#64),
           Val.int .w64 (runSymAddr pl 33),
           Val.v128 (w3 ++ w2), Val.int .w64 (ab 0 + 1184#64),
           Val.v128 (w5 ++ w4), Val.int .w64 (ab 0 + 1200#64),
           Val.int .w64 lPtr, Val.int .w64 w0, Val.int .w64 (ab 0 + 1232#64),
           Val.int .w64 lCapW, Val.int .w64 sretPtr, Val.int .w64 storesPtr, Val.int .w64 w1]
          (fun env' => ProofLib.V4.wpTerm (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab)
            .erased (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) 80
            (ProofLib.V4.wpBlockTerm (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab)
              .erased (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) {}
              cliRunFnSplit ab retPost tailPost (fun o _ => onExit o))
            retPost tailPost (ProofLib.V4.Term.br 102 [80, 79, 78, 77, 75]) env')) :
    (ptsToUninit (ab 0) 40 ∗
      ptsTo (ab 0 + 672#64) .full (leBytes128 (w3 ++ w2)) ∗
      ptsTo (ab 0 + 688#64) .full (leBytes128 (w5 ++ w4)) ∗
      ptsToU64 (ab 0 + 704#64) .full w6 ∗
      ptsToUninit (ab 0 + 992#64) 240 ∗
      ptsToUninit (ab 0 + 1232#64) 56 ∗
      ptsTo (ab 0 + 1288#64) .full (leBytes128 (w8 ++ w7)) ∗
      ptsTo (ab 0 + 1304#64) .full (leBytes128 (w10 ++ w9)) ∗
      ptsTo (ab 0 + 1320#64) .full (leBytes128 (w12 ++ w11)) ∗
      ptsTo (ab 0 + 1336#64) .full (leBytes128 (w14 ++ w13)) ∗
      ptsTo (ab 0 + 1352#64) .full (leBytes128 (w16 ++ w15)) ∗
      ptsTo (ab 0 + 1368#64) .full (leBytes128 (w18 ++ w17)) ∗
      ptsTo (ab 0 + 1384#64) .full (leBytes128 (w20 ++ w19)) ∗
      ptsTo (ab 0 + 1400#64) .full (leBytes128 (w22 ++ w21)) ∗
      ptsTo (ab 0 + 1416#64) .full (leBytes128 (w24 ++ w23)) ∗
      ptsTo (ab 0 + 1432#64) .full (leBytes128 (w26 ++ w25)) ∗
      ptsTo (ab 0 + 1448#64) .full (leBytes128 (w28 ++ w27)) ∗
      ptsTo (ab 0 + 1464#64) .full (leBytes128 (w30 ++ w29)) ∗
      ptsToUninit (ab 0 + 5968#64) 232 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 78
        [Val.int .w64 w1, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 lCapW, Val.int .w64 (ab 0 + 1232#64), Val.int .w64 (ab 0 + 5968#64),
         Val.int .w64 w0, Val.int .w64 lPtr] := by
  refine Entails.trans (by sep_perm)
    (run_b78_to_b80_ok storesPtr sretPtr lCapW lPtr
      w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
      w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30
      (ptsToUninit (ab 0) 40 ∗ ptsToUninit (ab 0 + 1232#64) 56 ∗ F) hw0NotNeg1 ?_)
  have hM1232 := uninit_merge_2 (p := ab 0 + 1232#64) (m := 56) (n := 192) (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM1232
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 56 ∗ ptsToUninit (ab 0 + 1288#64) 192) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hM1232) ?_
  exact Entails.trans (by sep_perm)
    (run_b80_precall_ok storesPtr sretPtr lCapW lPtr
      w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
      w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30
      (ptsToUninit (ab 0 + 672#64) 40 ∗ ptsToUninit (ab 0 + 5968#64) 232 ∗ F)
      (Entails.trans (by sep_perm) hCall))

/-! ## 3. `SignalMessage` Sub-Arm (`B66 -> B115 | B67 -> B79 -> B101 -> B102`) -/

set_option maxHeartbeats 800000 in
private theorem run_b66_sm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (hSmTry : ∀ sr sl dq bs pa sa, ops.signalMsgTryFromDom bs →
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
        (signalMessageTryFromSpec m.Heap m.Block sr sl dq bs pa sa
          ops.tryFromPhys ops.tryFromSlots ops.callStack ops.signalMsgTryFromEval))
    (hDecSig : ∀ sr smP rP lP sP iP nP dSm dR dL dFs dTp tr sm smA rN rD lN lD c1 c2 c3 tp pa sa,
      AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
        (ratchetDecryptSignalSpec m hops abortEnv sr smP rP lP sP iP nP dSm dR dL dFs dTp tr
          sm smA rN rD lN lD c1 c2 c3 tp pa sa))
    (storesPtr sretPtr inPtr nextPtr lPtr rPtr : BitVec 64)
    (lCap rCap paCur saCur : Nat) (padMe7 rPad7 : List (BitVec 8))
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (body tape : List (BitVec 8)) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0)
    (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inPtr.toNat + (body.length + 1) ≤ 2 ^ 64) (hbody_le : body.length ≤ 2097152)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hlBnd : lPtr.toNat + lCap ≤ 2 ^ 64) (hpadMe7 : padMe7.length = 7)
    (hrLe : rName.length ≤ rCap) (hr63 : rCap < 2 ^ 63) (hrNe : rPtr ≠ 0#64)
    (hrBnd : rPtr.toNat + rCap ≤ 2 ^ 64) (hrPad7 : rPad7.length = 7)
    (hStack : 96 + m.freeStackNeed + ops.callStack + hops.hrmStack ≤ maxCallee)
    (hDomTry : ops.signalMsgTryFromDom body)
    (hDomDec : ∀ sm, ops.signalMsgTryFromEval body = .ok sm →
      hops.decSignalDom tree sm rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape)
    (hPanicFs :
      (match ops.signalMsgTryFromEval body with
       | .error _ => false
       | .ok sm => (hops.decSignalEval tree.entries sm rName rDev lName lDev
           st.identityOwn st.identityPeers st.sessions tape).isPanic) = true → dqFs = .full)
    (hPhys : ops.tryFromPhys + hops.hrmPhys body.length ≤ paCur)
    (hSlots : ops.tryFromSlots + hops.hrmSlots body.length ≤ saCur)
    (hRet :
      match ops.signalMsgTryFromEval body with
      | .error _ =>
        ∀ (pa' sa' : Nat),
          paCur - (ops.tryFromPhys + hops.hrmPhys body.length) ≤ pa' →
          saCur - (ops.tryFromSlots + hops.hrmSlots body.length) ≤ sa' →
          (CliRunResultOwn pl m.Block sretPtr none ∗
            ptsTo (inPtr + 1#64) dqIn body ∗
            CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
            openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗
            ptsToUninit storesPtr 320 ∗
            ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 32 ∗
            ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 800#64) 48 ∗
            ptsToUninit (ab 0 + 896#64) 16 ∗ ptsToUninit (ab 0 + 1120#64) 112 ∗
            ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗ F) ⊢ retPost []
      | .ok sm =>
        match hops.decSignalEval tree.entries sm rName rDev lName lDev
            st.identityOwn st.identityPeers st.sessions tape with
        | .panic => True
        | .err =>
          ∀ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
            paCur - (ops.tryFromPhys + hops.hrmPhys body.length) ≤ pa' →
            saCur - (ops.tryFromSlots + hops.hrmSlots body.length) ≤ sa' →
            (CliRunResultOwn pl m.Block sretPtr none ∗
              ptsTo (inPtr + 1#64) dqIn body ∗
              CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
              openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗
              ptsToUninit storesPtr 320 ∗
              ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 32 ∗
              ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 800#64) 48 ∗
              ptsToUninit (ab 0 + 896#64) 16 ∗ ptsToUninit (ab 0 + 1120#64) 112 ∗
              ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗ F) ⊢ retPost []
        | .ok (pt, c1, c2, c3) =>
          ∀ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
            paCur - (ops.tryFromPhys + hops.hrmPhys body.length) ≤ pa' →
            saCur - (ops.tryFromSlots + hops.hrmSlots body.length) ≤ sa' →
            let st' : StoresState := { st with identityOwn := c1, identityPeers := c2, sessions := c3 }
            (CliRunResultOwn pl m.Block sretPtr (some (st', pt)) ∗
              ptsTo (inPtr + 1#64) dqIn body ∗
              CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
              openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗
              ptsToUninit storesPtr 320 ∗
              ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 32 ∗
              ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 800#64) 48 ∗
              ptsToUninit (ab 0 + 896#64) 16 ∗ ptsToUninit (ab 0 + 1120#64) 112 ∗
              ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗ F) ⊢ retPost []) :
    (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 552#64) .full rPtr ∗
      ptsTo (ab 0 + 560#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) ∗
      ptsTo rPtr .full rName ∗ VecU8Tail m.Block rCap rPtr .full rName ∗
      ptsToU64 (ab 0 + 608#64) .full (BitVec.ofNat 64 lCap) ∗
      ptsToU64 (ab 0 + 616#64) .full lPtr ∗
      ptsTo (ab 0 + 624#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsTo (inPtr + 1#64) dqIn body ∗
      StoresOwn pl m.Block storesPtr .full st ∗
      CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
      openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap paCur saCur ∗
      (if (match ops.signalMsgTryFromEval body with
           | .error _ => false
           | .ok sm => (hops.decSignalEval tree.entries sm rName rDev lName lDev
               st.identityOwn st.identityPeers st.sessions tape).isPanic)
        then abortEnv else emp) ∗
      ptsToUninit sretPtr 344 ∗
      ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 800#64) 48 ∗
      ptsToUninit (ab 0 + 896#64) 16 ∗ ptsToUninit (ab 0 + 1120#64) 112 ∗
      ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 66
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 (ab 0 + 1232#64), Val.int .w64 inPtr,
         Val.int .w64 (BitVec.ofNat 64 (body.length + 1)), Val.int .w64 lPtr] := by
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hAbAl : (ab 0).toNat % 16 = 0 := hAb.2.2.1
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hpl_hrm : CliHrmPlacement pl := hpl.hrm
  have hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl := cliAllLoadedCtx_to_storesDrop hctx
  have hctx_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hLenSub : BitVec.ofNat 64 (body.length + 1) - 1#64 = BitVec.ofNat 64 body.length := by bv_omega
  have hBodyBnd : (inPtr + 1#64).toNat + body.length ≤ 2 ^ 64 := by bv_omega
  dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat prog_pure)
  rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 120) (n := 224) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Call `sym = 29, cc = 2` (`SignalMessage::try_from`)
  have hOk29 := hSmTry (ab 0 + 1232#64) (inPtr + 1#64) dqIn body paCur saCur hDomTry
  refine Entails.trans ?_ (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab)
    (sretPtr := ab 0 + 1232#64) (xs := [inPtr + 1#64, BitVec.ofNat 64 body.length])
    29 2 2 (by dsimp [signalMessageTryFromSpec]; omega) hOk29 (runSymAddr_29 pl) (by decide)
    (by
      dsimp [ProofLib.V4.envGetList, ProofLib.V4.envGet]
      rw [hLenSub]; rfl)
    rfl
    (fun rb => by
      dsimp only [signalMessageTryFromSpec, runRegsOfGprs, ProofLib.Arm64.V5.aapcs64GprVals,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; rfl)
    (fun _ _ => rfl))
  dsimp only [signalMessageTryFromSpec, runRegsOfGprs,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have hTryPure :
      ab 0 + 1232#64 = ab 0 + 1232#64 ∧ inPtr + 1#64 = inPtr + 1#64 ∧
      BitVec.ofNat 64 body.length = BitVec.ofNat 64 body.length ∧
      body.length ≤ 2097152 ∧ (ab 0 + 1232#64).toNat % 8 = 0 ∧ (ab 0 + 1232#64).toNat + 120 ≤ 2 ^ 64 ∧
      (inPtr + 1#64).toNat + body.length ≤ 2 ^ 64 ∧
      ops.tryFromPhys ≤ paCur ∧ ops.tryFromSlots ≤ saCur :=
    ⟨rfl, rfl, rfl, hbody_le, by bv_omega, by bv_omega, hBodyBnd, by omega, by omega⟩
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 120 ∗ ptsTo (inPtr + 1#64) dqIn body ∗ m.Heap paCur saCur) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left hTryPure Entails.rfl) (AtomSep.sepImp_intro ?_)
  dsimp only [runWpOps]
  rw [sepConj_comm]
  refine sepExists_l fun pa1 => sepExists_l fun sa1 => pure_l fun ⟨hPa1, hSa1⟩ => ?_
  simp only [sepConj_assoc]
  -- Split `ab 0 + 9136..9184` (48 B) into 3 × 16 B for B66's stores.
  rw [ptsToUninit_add (addr := ab 0 + 9136#64) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (addr := (ab 0 + 9136#64) + 16#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Case split on `ops.signalMsgTryFromEval body`!
  cases hTry : ops.signalMsgTryFromEval body with
  | error err =>
    rw [hTry] at hRet; dsimp only [SignalMessageResultOwn] at hRet ⊢
    refine sepExists_l fun tail64 => pure_l fun ⟨_, hTail64⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- Convert `SignalProtocolErrorOwn` to `SignalProtocolErrorAnyOwn`, then detach 48 B at `1240..1288`.
    refine Entails.trans (by sep_perm :
      _ ⊢ LibsignalBinary.Proofs.Protocol.DefsLayout.SignalProtocolErrorOwn m.Block (ab 0 + 1240#64) .full err ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (speOwn_to_any m.Block (ab 0 + 1240#64) .full err)) ?_
    refine Entails.trans (sepConj_mono_left _ (speAnyOwn_detach m.Block (ab 0 + 1240#64))) ?_
    refine sepExists_l fun wSpe => sepExists_l fun bs40 => pure_l fun ⟨_, hbs40, _, _⟩ => ?_
    let bs48 := leBytes64 wSpe ++ bs40
    have hbs48 : bs48.length = 48 := by simp [bs48, leBytes64, hbs40]
    have hJoin48 : (ptsToU64 (ab 0 + 1240#64) .full wSpe ∗ ptsTo (ab 0 + 1248#64) .full bs40) =
        ptsTo (ab 0 + 1240#64) .full bs48 := by
      dsimp only [ptsToU64, bs48]
      rw [ptsTo_append (addr := ab 0 + 1240#64) (by simp [leBytes64, hbs40])]
      rw [show (leBytes64 wSpe).length = 8 from rfl]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hS48 := ptsTo_split_48_3x16 (ab 0 + 1240#64) bs48 hbs48
    have hD48 := ptsTo_split_48_3x16 (ab 0 + 9136#64) bs48 hbs48
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hS48 hD48
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 1240#64) .full wSpe ∗ ptsTo (ab 0 + 1248#64) .full bs40) ∗ _) ?_
    rw [hJoin48, hS48]
    prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE]
    rw [show ((vecNoneNicheWord + 1#64) == 0#64) = true by decide]
    simp only [↓reduceIte]
    -- Reassemble `SignalProtocolErrorAnyOwn` at `ab 0 + 9136#64`!
    have hReSpe9136 : (ptsTo (ab 0 + 9136#64) .full (leBytes128 (word128OfBytesLE (bs48.take 16) 0)) ∗
        ptsTo (ab 0 + 9152#64) .full (leBytes128 (word128OfBytesLE ((bs48.drop 16).take 16) 0)) ∗
        ptsTo (ab 0 + 9168#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 32) 0)) ∗
        SpeDetached m.Block wSpe bs40) ⊢ SignalProtocolErrorAnyOwn m.Block (ab 0 + 9136#64) .full := by
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo (ab 0 + 9136#64) .full (leBytes128 (word128OfBytesLE (bs48.take 16) 0)) ∗
            ptsTo (ab 0 + 9152#64) .full (leBytes128 (word128OfBytesLE ((bs48.drop 16).take 16) 0)) ∗
            ptsTo (ab 0 + 9168#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 32) 0))) ∗
          SpeDetached m.Block wSpe bs40) ?_
      rw [← hD48]
      have hSp : ptsTo (ab 0 + 9136#64) .full bs48 =
          ptsToU64 (ab 0 + 9136#64) .full wSpe ∗ ptsTo (ab 0 + 9144#64) .full bs40 := by
        dsimp only [ptsToU64, bs48]
        rw [ptsTo_append (addr := ab 0 + 9136#64) (by simp [leBytes64, hbs40])]
        rw [show (leBytes64 wSpe).length = 8 from rfl]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hSp]
      have hR := MainRunReloc.speAnyOwn_reattach m.Block (ab 0 + 9136#64) wSpe bs40 (by bv_omega)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hR
      exact Entails.trans (by sep_perm) hR
    -- Forget `ab 0 + 1232..1352` (120B), `ab 0 + 608..640` (32B), `ab 0 + 560..576` (16B), and convert `l` & `r` tails to `RawHeapBuf`.
    have hFgt1232 : (ptsToU64 (ab 0 + 1232#64) .full vecNoneNicheWord ∗
        ptsTo (ab 0 + 1240#64) .full (leBytes128 (word128OfBytesLE (bs48.take 16) 0)) ∗
        ptsTo (ab 0 + 1256#64) .full (leBytes128 (word128OfBytesLE ((bs48.drop 16).take 16) 0)) ∗
        ptsTo (ab 0 + 1272#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 32) 0)) ∗
        ptsTo (ab 0 + 1288#64) .full tail64) ⊢ |==> ptsToUninit (ab 0 + 1232#64) 120 := by
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU64 (ab 0 + 1232#64) .full vecNoneNicheWord ∗
          (ptsTo (ab 0 + 1240#64) .full (leBytes128 (word128OfBytesLE (bs48.take 16) 0)) ∗
            ptsTo (ab 0 + 1256#64) .full (leBytes128 (word128OfBytesLE ((bs48.drop 16).take 16) 0)) ∗
            ptsTo (ab 0 + 1272#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 32) 0))) ∗
          ptsTo (ab 0 + 1288#64) .full tail64) ?_
      rw [← hS48]
      refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _)
        (sepConj_mono (bupd_forget_bytes _ _ hbs48) (bupd_forget_bytes _ _ hTail64))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _))
        (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hM1 := uninit_merge_2 (p := ab 0 + 1232#64) (m := 8) (n := 48) (by decide)
      have hM2 := uninit_merge_2 (p := ab 0 + 1232#64) (m := 56) (n := 64) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM1 hM2
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 48) ∗
          ptsToUninit (ab 0 + 1288#64) 64) ?_
      exact Entails.trans (sepConj_mono_left _ hM1) hM2
    have hFgt608 : (ptsToU64 (ab 0 + 608#64) .full (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (ab 0 + 616#64) .full lPtr ∗
        ptsTo (ab 0 + 624#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7)) ⊢
        |==> ptsToUninit (ab 0 + 608#64) 32 := by
      refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _)
        (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_bytes (n := 16) _ _ (by simp [leBytes64, hpadMe7])))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _))
        (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hM1 := uninit_merge_2 (p := ab 0 + 608#64) (m := 8) (n := 8) (by decide)
      have hM2 := uninit_merge_2 (p := ab 0 + 608#64) (m := 16) (n := 16) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM1 hM2
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 608#64) 8 ∗ ptsToUninit (ab 0 + 616#64) 8) ∗
          ptsToUninit (ab 0 + 624#64) 16) ?_
      exact Entails.trans (sepConj_mono_left _ hM1) hM2
    have hFgt560 : ptsTo (ab 0 + 560#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) ⊢
        |==> ptsToUninit (ab 0 + 560#64) 16 :=
      bupd_forget_bytes (n := 16) _ _ (by simp [leBytes64, hrPad7])
    have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost) 115 (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU64 (ab 0 + 1232#64) .full vecNoneNicheWord ∗
            ptsTo (ab 0 + 1240#64) .full (leBytes128 (word128OfBytesLE (bs48.take 16) 0)) ∗
            ptsTo (ab 0 + 1256#64) .full (leBytes128 (word128OfBytesLE ((bs48.drop 16).take 16) 0)) ∗
            ptsTo (ab 0 + 1272#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 32) 0)) ∗
            ptsTo (ab 0 + 1288#64) .full tail64) ∗
          (ptsToU64 (ab 0 + 608#64) .full (BitVec.ofNat 64 lCap) ∗
            ptsToU64 (ab 0 + 616#64) .full lPtr ∗
            ptsTo (ab 0 + 624#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7)) ∗
          ptsTo (ab 0 + 560#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7)) ∗
        (ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName) ∗
        (ptsTo rPtr .full rName ∗ VecU8Tail m.Block rCap rPtr .full rName) ∗
        (ptsTo (ab 0 + 9136#64) .full (leBytes128 (word128OfBytesLE (bs48.take 16) 0)) ∗
          ptsTo (ab 0 + 9152#64) .full (leBytes128 (word128OfBytesLE ((bs48.drop 16).take 16) 0)) ∗
          ptsTo (ab 0 + 9168#64) .full (leBytes128 (word128OfBytesLE (bs48.drop 32) 0)) ∗
          SpeDetached m.Block wSpe bs40) ∗ _) ?_
    refine Entails.trans (sepConj_mono
      (sepConj_mono hFgt1232 (sepConj_mono hFgt608 hFgt560))
      (sepConj_mono (bupd_vecTail_to_raw m.Block lCap lPtr lName hlLe hlNe)
        (sepConj_mono (bupd_vecTail_to_raw m.Block rCap rPtr rName hrLe hrNe)
          (sepConj_mono_left _ hReSpe9136)))) ?_
    refine bupd_elim_3 ?_
    refine Entails.trans (by sep_perm : _ ⊢ |==> RawHeapBuf m.Block lCap lPtr ∗
      (|==> RawHeapBuf m.Block rCap rPtr ∗ _)) (bupd_elim_l (Entails.trans (by sep_perm :
        _ ⊢ |==> RawHeapBuf m.Block rCap rPtr ∗ _) (bupd_elim_l ?_)))
    have hM1232 : (ptsToUninit (ab 0 + 1232#64) 120 ∗ ptsToUninit (ab 0 + 1352#64) 224) ⊢
        ptsToUninit (ab 0 + 1232#64) 344 := by
      have h := uninit_merge_2 (p := ab 0 + 1232#64) (m := 120) (n := 224) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 1232#64) 120 ∗ ptsToUninit (ab 0 + 1352#64) 224) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hM1232) ?_
    refine Entails.trans (by sep_perm)
      (run_b115_ok m storesPtr sretPtr lPtr rPtr lCap rCap pa1 sa1 st
        (ptsTo (inPtr + 1#64) dqIn body ∗ CoinsState pl dqTape nextPtr tape ∗
          CliHwStorageInv pl ∗ openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗
          ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 560#64) 16 ∗
          ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 800#64) 48 ∗
          ptsToUninit (ab 0 + 896#64) 16 ∗ ptsToUninit (ab 0 + 1120#64) 112 ∗
          ptsToUninit (ab 0 + 1232#64) 344 ∗ F)
        hpl_d hctx_d hrt hm (by omega) hsret hl63 hr63 ?_)
    -- Forget `ptsToU64 (ab 0 + 544)` & `ptsToU64 (ab 0 + 552)` and merge into `ab 0 + 544..576` (32 B).
    have hFgt544 : (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗ ptsToUninit (ab 0 + 560#64) 16) ⊢
        |==> ptsToUninit (ab 0 + 544#64) 32 := by
      refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _) (sepConj_mono_left _ (bupd_forget_u64 _ _))) ?_
      refine bupd_elim_l (Entails.trans (by sep_perm : _ ⊢ |==> ptsToUninit (ab 0 + 552#64) 8 ∗ _)
        (bupd_elim_l (Entails.trans ?_ (bupd_intro _))))
      have hM1 := uninit_merge_2 (p := ab 0 + 544#64) (m := 8) (n := 8) (by decide)
      have hM2 := uninit_merge_2 (p := ab 0 + 544#64) (m := 16) (n := 16) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM1 hM2
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 544#64) 8 ∗ ptsToUninit (ab 0 + 552#64) 8) ∗
          ptsToUninit (ab 0 + 560#64) 16) ?_
      exact Entails.trans (sepConj_mono_left _ hM1) hM2
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗ ptsToUninit (ab 0 + 560#64) 16) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hFgt544) (bupd_elim_l ?_)
    exact Entails.trans (by sep_perm) (hRet pa1 sa1 (by omega) (by omega))
  | ok sm =>
    rw [hTry] at hRet hPanicFs; dsimp only at hRet hPanicFs ⊢
    have hSmDom := hDomDec sm hTry
    have hSmSerLen := ops.signalMsgTryFrom_ser_len body sm hDomTry hTry
    -- Detach `SignalMessageOwn` at `ab 0 + 1232#64` (120 B)
    refine Entails.trans (sepConj_mono_left _ (smOwn_detach m.Block (ab 0 + 1232#64) sm sm.addresses)) ?_
    refine sepExists_l fun pqCap => sepExists_l fun bs120 =>
      pure_l fun ⟨_, hbs120, hpq63, hw0Eq⟩ => ?_
    have hS120 := ptsTo_split_120 (ab 0 + 1232#64) bs120 hbs120
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hS120
    rw [hS120]
    prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE]
    have hw0NotNeg1 : (word64OfBytesLE bs120 0 + 1#64 == 0#64) = false := by
      rw [hw0Eq]; apply beq_false_of_ne; intro h; bv_omega
    simp only [hw0NotNeg1, Bool.false_eq_true, ↓reduceIte]
    -- Forget `ab 0 + 1232..1288` (56B) so `run_b67_to_b101_call_ok` has `ptsToUninit (ab 0 + 1232#64) 56`.
    have hFgt1232_56 : (ptsToU64 (ab 0 + 1232#64) .full (word64OfBytesLE bs120 0) ∗
        ptsTo (ab 0 + 1240#64) .full (leBytes128 (word128OfBytesLE ((bs120.drop 8).take 16) 0)) ∗
        ptsTo (ab 0 + 1256#64) .full (leBytes128 (word128OfBytesLE ((bs120.drop 24).take 16) 0)) ∗
        ptsTo (ab 0 + 1272#64) .full (leBytes128 (word128OfBytesLE ((bs120.drop 40).take 16) 0))) ⊢
        |==> ptsToUninit (ab 0 + 1232#64) 56 := by
      have hB := bupd_forget_uninit_block_16s (ab 0 + 1240#64)
        [word128OfBytesLE ((bs120.drop 8).take 16) 0,
         word128OfBytesLE ((bs120.drop 24).take 16) 0,
         word128OfBytesLE ((bs120.drop 40).take 16) 0] (by simp)
      simp only [ptsTo16s, List.length_cons, List.length_nil, Nat.zero_add,
        Nat.reduceAdd, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp] at hB
      refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _) hB)
        (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hM := uninit_merge_2 (p := ab 0 + 1232#64) (m := 8) (n := 48) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM; exact hM
    have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost) 67 (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full (word64OfBytesLE bs120 0) ∗
          ptsTo (ab 0 + 1240#64) .full (leBytes128 (word128OfBytesLE ((bs120.drop 8).take 16) 0)) ∗
          ptsTo (ab 0 + 1256#64) .full (leBytes128 (word128OfBytesLE ((bs120.drop 24).take 16) 0)) ∗
          ptsTo (ab 0 + 1272#64) .full (leBytes128 (word128OfBytesLE ((bs120.drop 40).take 16) 0))) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hFgt1232_56) (bupd_elim_l ?_)
    -- Run abstract `B67 -> B79 -> B101 (pre-call)`!
    refine Entails.trans (by sep_perm)
      (run_b67_to_b101_call_ok (word64OfBytesLE bs120 0) storesPtr sretPtr
        (BitVec.ofNat 64 lCap) lPtr
        (word128OfBytesLE ((bs120.drop 8).take 16) 0)
        (word128OfBytesLE ((bs120.drop 24).take 16) 0)
        (word128OfBytesLE ((bs120.drop 40).take 16) 0)
        (word128OfBytesLE ((bs120.drop 56).take 16) 0)
        (word128OfBytesLE ((bs120.drop 72).take 16) 0)
        (word128OfBytesLE ((bs120.drop 88).take 16) 0)
        (word128OfBytesLE (bs120.drop 104) 0) _ ?_)
    -- Reattach `SignalMessageOwn` at `ab 0 + 1232#64`!
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full (word64OfBytesLE bs120 0) ∗
          ptsTo (ab 0 + 1240#64) .full (leBytes128 (word128OfBytesLE ((bs120.drop 8).take 16) 0)) ∗
          ptsTo (ab 0 + 1256#64) .full (leBytes128 (word128OfBytesLE ((bs120.drop 24).take 16) 0)) ∗
          ptsTo (ab 0 + 1272#64) .full (leBytes128 (word128OfBytesLE ((bs120.drop 40).take 16) 0)) ∗
          ptsTo (ab 0 + 1288#64) .full (leBytes128 (word128OfBytesLE ((bs120.drop 56).take 16) 0)) ∗
          ptsTo (ab 0 + 1304#64) .full (leBytes128 (word128OfBytesLE ((bs120.drop 72).take 16) 0)) ∗
          ptsTo (ab 0 + 1320#64) .full (leBytes128 (word128OfBytesLE ((bs120.drop 88).take 16) 0)) ∗
          ptsTo (ab 0 + 1336#64) .full (leBytes128 (word128OfBytesLE (bs120.drop 104) 0))) ∗
        SmDetached m.Block sm sm.addresses bs120 ∗ _) ?_
    rw [← hS120]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (ab 0 + 1232#64) .full bs120 ∗ SmDetached m.Block sm sm.addresses bs120) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (smOwn_reattach m.Block (by bv_omega))) ?_
    -- Borrow `remote` at `544` and `local` at `608` with `dqHalf` so `(rCap, rPtr)` & `(lCap, lPtr)` survive!
    have hRemBorrow :
        (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗
          ptsTo (ab 0 + 560#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) ∗
          ptsTo rPtr .full rName ∗ VecU8Tail m.Block rCap rPtr .full rName) ⊢
        CliAddressOwn m.Block (ab 0 + 544#64) dqHalf rName rDev ∗
        (ptsToU64 (ab 0 + 544#64) dqHalf (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 544#64 + 8#64) dqHalf rPtr ∗
          ptsTo (ab 0 + 544#64 + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) ∗
          (if rCap = 0 then emp else ptsTo rPtr dqHalf rName) ∗
          VecU8Tail m.Block rCap rPtr .full rName) := by
      have h := cliAddressOwn_borrow_half m.Block (dst := ab 0 + 544#64) (dev := rDev)
        (by bv_omega) hrLe hr63 hrNe hrBnd hrPad7
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
      exact h
    have hLocBorrow :
        (ptsToU64 (ab 0 + 608#64) .full (BitVec.ofNat 64 lCap) ∗
          ptsToU64 (ab 0 + 616#64) .full lPtr ∗
          ptsTo (ab 0 + 624#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName) ⊢
        CliAddressOwn m.Block (ab 0 + 608#64) dqHalf lName lDev ∗
        (ptsToU64 (ab 0 + 608#64) dqHalf (BitVec.ofNat 64 lCap) ∗
          ptsToU64 (ab 0 + 608#64 + 8#64) dqHalf lPtr ∗
          ptsTo (ab 0 + 608#64 + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
          (if lCap = 0 then emp else ptsTo lPtr dqHalf lName) ∗
          VecU8Tail m.Block lCap lPtr .full lName) := by
      have h := cliAddressOwn_borrow_half m.Block (dst := ab 0 + 608#64) (dev := lDev)
        (by bv_omega) hlLe hl63 hlNe hlBnd hpadMe7
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
      exact h
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗
          ptsTo (ab 0 + 560#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) ∗
          ptsTo rPtr .full rName ∗ VecU8Tail m.Block rCap rPtr .full rName) ∗
        (ptsToU64 (ab 0 + 608#64) .full (BitVec.ofNat 64 lCap) ∗
          ptsToU64 (ab 0 + 616#64) .full lPtr ∗
          ptsTo (ab 0 + 624#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName) ∗
        StoresOwn pl m.Block storesPtr .full st ∗ _) ?_
    refine Entails.trans (sepConj_mono hRemBorrow (sepConj_mono hLocBorrow Entails.rfl)) ?_
    refine Entails.trans (by sep_perm : _ ⊢ StoresOwn pl m.Block storesPtr .full st ∗ _) ?_
    unfold StoresOwn
    refine Entails.trans (sepConj_mono_left _ (pure_sepConj_elim_left fun _ => Entails.rfl)) ?_
    -- Call `sym = 39, cc = 16` (`libsignal_cli_ratchet::decrypt_signal`)!
    have hSym22 := runSymAddr_22 pl
    have hSym23 := runSymAddr_23 pl
    have hOk39 := hDecSig (ab 0 + 800#64) (ab 0 + 1232#64) (ab 0 + 544#64) (ab 0 + 608#64)
      (storesPtr + 240#64) storesPtr nextPtr .full dqHalf dqHalf dqFs dqTape
      tree sm sm.addresses rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape pa1 sa1
    refine Entails.trans ?_ (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab)
      (sretPtr := ab 0 + 800#64)
      (xs := [ab 0 + 1232#64, ab 0 + 544#64, ab 0 + 608#64,
        storesPtr + 240#64, pl.atomAddr sessionStoreVtAtom.id,
        storesPtr, pl.atomAddr identityStoreVtAtom.id])
      39 16 7 (by dsimp [ratchetDecryptSignalSpec]; omega) hOk39 (runSymAddr_39 pl) (by decide)
      (by
        dsimp [ProofLib.V4.envGetList, ProofLib.V4.envGet]
        rw [hSym22, hSym23]; rfl)
      rfl
      (fun rb => by
        dsimp only [ratchetDecryptSignalSpec, runRegsOfGprs, ProofLib.Arm64.V5.aapcs64GprVals,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; rfl)
      (fun _ _ => rfl))
    dsimp only [ratchetDecryptSignalSpec, runRegsOfGprs,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    have hDecPure :
        ab 0 + 800#64 = ab 0 + 800#64 ∧ ab 0 + 1232#64 = ab 0 + 1232#64 ∧
        ab 0 + 544#64 = ab 0 + 544#64 ∧ ab 0 + 608#64 = ab 0 + 608#64 ∧
        storesPtr + 240#64 = storesPtr + 240#64 ∧
        pl.atomAddr sessionStoreVtAtom.id = pl.atomAddr sessionStoreVtAtom.id ∧
        storesPtr = storesPtr ∧
        pl.atomAddr identityStoreVtAtom.id = pl.atomAddr identityStoreVtAtom.id ∧
        ab 0 + 800#64 ≠ 0#64 ∧ (ab 0 + 800#64).toNat % 8 = 0 ∧ (ab 0 + 800#64).toNat + 48 ≤ 2 ^ 64 ∧
        ab 0 + 1232#64 ≠ 0#64 ∧ (ab 0 + 1232#64).toNat % 8 = 0 ∧
        ab 0 + 544#64 ≠ 0#64 ∧ (ab 0 + 544#64).toNat % 8 = 0 ∧
        ab 0 + 608#64 ≠ 0#64 ∧ (ab 0 + 608#64).toNat % 8 = 0 ∧
        storesPtr + 240#64 ≠ 0#64 ∧ (storesPtr + 240#64).toNat % 8 = 0 ∧
        storesPtr ≠ 0#64 ∧ storesPtr.toNat % 8 = 0 ∧ storesPtr.toNat + 80 ≤ 2 ^ 64 ∧
        sm.addresses = sm.addresses ∧
        ((hops.decSignalEval tree.entries sm rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape).isPanic = true → dqFs = .full) ∧
        hops.decSignalDom tree sm rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape ∧
        hops.hrmPhys sm.serialized.length ≤ pa1 ∧ hops.hrmSlots sm.serialized.length ≤ sa1 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       run_ab0_add_ne_zero hAb (by omega) 800 (by decide), by bv_omega, by bv_omega,
       run_ab0_add_ne_zero hAb (by omega) 1232 (by decide), by bv_omega,
       run_ab0_add_ne_zero hAb (by omega) 544 (by decide), by bv_omega,
       run_ab0_add_ne_zero hAb (by omega) 608 (by decide), by bv_omega,
       by bv_omega, by bv_omega, hstores_nz, hstores_al, by omega,
       rfl, hPanicFs, hSmDom, by rw [hSmSerLen]; omega, by rw [hSmSerLen]; omega⟩
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 800#64) 48 ∗ SignalMessageOwn m.Block (ab 0 + 1232#64) .full sm sm.addresses ∗
        CliAddressOwn m.Block (ab 0 + 544#64) dqHalf rName rDev ∗
        CliAddressOwn m.Block (ab 0 + 608#64) dqHalf lName lDev ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block storesPtr 1#64 0 .full st.identityOwn ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full st.identityPeers ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 240#64)
          (pl.atomAddr cst8Atom.id) 8 .full st.sessions ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        AtomSep.fsTreeOwn dqFs tree ∗ m.Heap pa1 sa1 ∗
        (if (hops.decSignalEval tree.entries sm rName rDev lName lDev
            st.identityOwn st.identityPeers st.sessions tape).isPanic then abortEnv else emp)) ∗ _) ?_
    refine sepConj_mono (pure_sepConj_intro_left hDecPure Entails.rfl) (AtomSep.sepImp_intro ?_)
    -- Shared post-`decrypt_signal` tail: drop `SignalMessage` (`sym=40`), rejoin `r` & `l`, call `run_b102_ok`!
    suffices hAfterDec : ∀ (optPt : Option (List (BitVec 8))) (pa2 sa2 : Nat)
        (c1 c2 c3 : List (List (BitVec 8) × List (BitVec 8)))
        (np' : BitVec 64) (tp' : List (BitVec 8)),
        let st' : StoresState := { st with identityOwn := c1, identityPeers := c2, sessions := c3 }
        ((CliRunResultOwn pl m.Block sretPtr (optPt.map fun pt => (st', pt)) ∗
          ptsTo (inPtr + 1#64) dqIn body ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
          openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗
          ptsToUninit storesPtr 320 ∗
          ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 32 ∗
          ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 800#64) 48 ∗
          ptsToUninit (ab 0 + 896#64) 16 ∗ ptsToUninit (ab 0 + 1120#64) 112 ∗
          ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗ F) ⊢ retPost []) →
        (LibsignalBinary.Proofs.Cli.ExtDepsTypes.PollReadyVecResultOwn m.Block (ab 0 + 800#64) optPt ∗
          SignalMessageOwn m.Block (ab 0 + 1232#64) .full sm sm.addresses ∗
          CliAddressOwn m.Block (ab 0 + 544#64) dqHalf rName rDev ∗
          CliAddressOwn m.Block (ab 0 + 608#64) dqHalf lName lDev ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block storesPtr 1#64 0 .full c1 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 240#64)
            (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗
          AtomSep.fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗
          (ptsToU64 (ab 0 + 544#64) dqHalf (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (ab 0 + 544#64 + 8#64) dqHalf rPtr ∗
            ptsTo (ab 0 + 544#64 + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) ∗
            (if rCap = 0 then emp else ptsTo rPtr dqHalf rName) ∗
            VecU8Tail m.Block rCap rPtr .full rName) ∗
          (ptsToU64 (ab 0 + 608#64) dqHalf (BitVec.ofNat 64 lCap) ∗
            ptsToU64 (ab 0 + 608#64 + 8#64) dqHalf lPtr ∗
            ptsTo (ab 0 + 608#64 + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
            (if lCap = 0 then emp else ptsTo lPtr dqHalf lName) ∗
            VecU8Tail m.Block lCap lPtr .full lName) ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 80#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 120#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 160#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 200#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 280#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir ∗
          ptsTo (inPtr + 1#64) dqIn body ∗ ptsToUninit sretPtr 344 ∗
          ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
          ptsToUninit (ab 0 + 1120#64) 112 ∗ ptsToUninit (ab 0 + 1352#64) 224 ∗
          ptsToUninit (ab 0 + 9136#64) 48 ∗ F) ⊢ _ by
      rw [sepConj_comm]
      cases hEv : hops.decSignalEval tree.entries sm rName rDev lName lDev
          st.identityOwn st.identityPeers st.sessions tape with
      | panic =>
        dsimp only; exact pure_sepConj_elim_left fun hF => False.elim hF
      | err =>
        rw [hEv] at hRet; dsimp only at hRet ⊢
        refine sepExists_l fun pa2 => sepExists_l fun sa2 =>
          sepExists_l fun c1 => sepExists_l fun c2 => sepExists_l fun c3 =>
          sepExists_l fun np' => sepExists_l fun tp' => pure_l fun ⟨hPa2, hSa2⟩ => ?_
        rw [hSmSerLen] at hPa2 hSa2
        exact Entails.trans (by sep_perm) (hAfterDec none pa2 sa2 c1 c2 c3 np' tp' (hRet pa2 sa2 np' tp' (by omega) (by omega)))
      | ok res =>
        rcases res with ⟨pt, c1, c2, c3⟩
        rw [hEv] at hRet; dsimp only at hRet ⊢
        refine sepExists_l fun pa2 => sepExists_l fun sa2 =>
          sepExists_l fun np' => sepExists_l fun tp' => pure_l fun ⟨hPa2, hSa2⟩ => ?_
        rw [hSmSerLen] at hPa2 hSa2
        exact Entails.trans (by sep_perm) (hAfterDec (some pt) pa2 sa2 c1 c2 c3 np' tp' (hRet pa2 sa2 np' tp' (by omega) (by omega)))
    intro optPt pa2 sa2 c1 c2 c3 np' tp' st' hGoal
    dsimp only [runWpOps]; v5_ipm_do (repeat prog_pure)
    -- Call `sym = 40, cc = 7` (`drop_glue<SignalMessage>`)!
    have hOk40 := cli_drop_glue_signal_message_atom_ok m (ab 0 + 1232#64) sm sm.addresses pa2 sa2
      hpl_d hctx_d hrt hm
    refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab) (xs := [ab 0 + 1232#64])
      40 7 1 (by dsimp [dropGlueSignalMessageSpec]; omega) hOk40 (runSymAddr_40 pl) (by decide)
      rfl rfl
      (fun rb => by
        dsimp only [dropGlueSignalMessageSpec, runRegsOfGprs, ProofLib.Arm64.V5.aapcs64GprVals,
          List.getD, List.getElem?_cons_zero, Option.getD]; rfl)
      (fun _ _ => rfl))
    dsimp only [dropGlueSignalMessageSpec, runRegsOfGprs,
      List.getD, List.getElem?_cons_zero, Option.getD]
    refine Entails.trans (by sep_perm :
      _ ⊢ (SignalMessageOwn m.Block (ab 0 + 1232#64) .full sm sm.addresses ∗ m.Heap pa2 sa2) ∗ _) ?_
    refine sepConj_mono (pure_sepConj_intro_left rfl Entails.rfl) (AtomSep.sepImp_intro ?_)
    dsimp only [runWpOps, wpOps]; prog_term
    -- Rejoin `remote` (`544`, keeping header words) and `local` (`608`, forgetting header) halves!
    have hRemRe := bupd_cliAddressOwn_rejoin_keep_hdr m.Block (dst := ab 0 + 544#64)
      (cap := rCap) (bufPtr := rPtr) (name := rName) (dev := rDev) (pad7 := rPad7) hrLe hr63 hrNe hrPad7
    have hLocRe := bupd_cliAddressOwn_rejoin_half m.Block (dst := ab 0 + 608#64)
      (cap := lCap) (bufPtr := lPtr) (name := lName) (dev := lDev) (pad7 := padMe7) hlLe hl63 hlNe hpadMe7
    have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost) 102 (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ ((CliAddressOwn m.Block (ab 0 + 544#64) dqHalf rName rDev ∗
            ptsToU64 (ab 0 + 544#64) dqHalf (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (ab 0 + 544#64 + 8#64) dqHalf rPtr ∗
            ptsTo (ab 0 + 544#64 + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) ∗
            (if rCap = 0 then emp else ptsTo rPtr dqHalf rName) ∗
            VecU8Tail m.Block rCap rPtr .full rName) ∗
          (CliAddressOwn m.Block (ab 0 + 608#64) dqHalf lName lDev ∗
            ptsToU64 (ab 0 + 608#64) dqHalf (BitVec.ofNat 64 lCap) ∗
            ptsToU64 (ab 0 + 608#64 + 8#64) dqHalf lPtr ∗
            ptsTo (ab 0 + 608#64 + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
            (if lCap = 0 then emp else ptsTo lPtr dqHalf lName) ∗
            VecU8Tail m.Block lCap lPtr .full lName)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono hRemRe hLocRe)) (bupd_elim_2 ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hM1232 : (ptsToUninit (ab 0 + 1232#64) 120 ∗ ptsToUninit (ab 0 + 1352#64) 224) ⊢
        ptsToUninit (ab 0 + 1232#64) 344 := by
      have h := uninit_merge_2 (p := ab 0 + 1232#64) (m := 120) (n := 224) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
    have hSt' : (LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block storesPtr 1#64 0 .full c1 ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 80#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 120#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 160#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 200#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 240#64)
          (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 280#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir) ⊢
        StoresOwn pl m.Block storesPtr .full st' := by
      unfold StoresOwn; exact pure_sepConj_intro_left hstores Entails.rfl
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 1232#64) 120 ∗ ptsToUninit (ab 0 + 1352#64) 224) ∗
        (LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block storesPtr 1#64 0 .full c1 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 80#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 120#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 160#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 200#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 240#64)
            (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 280#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir) ∗ _) ?_
    refine Entails.trans (sepConj_mono hM1232 (sepConj_mono_left _ hSt')) ?_
    refine Entails.trans (by sep_perm)
      (run_b102_ok m storesPtr sretPtr lPtr rPtr lCap rCap pa2 sa2 st' optPt
        (ptsTo (inPtr + 1#64) dqIn body ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
          openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗
          ptsToUninit (ab 0 + 560#64) 16 ∗ ptsToUninit (ab 0 + 608#64) 32 ∗
          ptsToUninit (ab 0 + 1120#64) 112 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗ F)
        hpl_hrm hpl_d hctx_d hctx_mc hrt hm hAbBnd hsret hstores (by omega) hl63 hr63 ?_)
    have hFgt544 : (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗ ptsToUninit (ab 0 + 560#64) 16) ⊢
        |==> ptsToUninit (ab 0 + 544#64) 32 := by
      refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _) (sepConj_mono_left _ (bupd_forget_u64 _ _))) ?_
      refine bupd_elim_l (Entails.trans (by sep_perm : _ ⊢ |==> ptsToUninit (ab 0 + 552#64) 8 ∗ _)
        (bupd_elim_l (Entails.trans ?_ (bupd_intro _))))
      have hM1 := uninit_merge_2 (p := ab 0 + 544#64) (m := 8) (n := 8) (by decide)
      have hM2 := uninit_merge_2 (p := ab 0 + 544#64) (m := 16) (n := 16) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM1 hM2
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 544#64) 8 ∗ ptsToUninit (ab 0 + 552#64) 8) ∗
          ptsToUninit (ab 0 + 560#64) 16) ?_
      exact Entails.trans (sepConj_mono_left _ hM1) hM2
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗ ptsToUninit (ab 0 + 560#64) 16) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hFgt544) (bupd_elim_l ?_)
    exact Entails.trans (by sep_perm) hGoal

/-! ## 4. `PreKeySignalMessage` Sub-Arm (`B77 -> B116 | B78 -> B79 -> B80 -> B102`) -/

set_option maxHeartbeats 800000 in
private theorem run_b77_pksm_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (hPksmTry : ops.allowPksmTryFrom → ∀ sr sl dq bs pa sa,
      AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
        (pksmTryFromSpec m.Heap m.Block sr sl dq bs pa sa ops.tryFromPhys ops.tryFromSlots ops.callStack))
    (hDecPk : ∀ sr ctP rP lP sP iP oP spkP kpkP nP dCt dR dL dSpk dFs dTp dSp tr pm ia rN rD lN lD
        c1 c2 c3 c4 c5 c6 c7 tp pa sa,
      AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
        (handshakeDecryptPrekeySpec m hops abortEnv sr ctP rP lP sP iP oP spkP kpkP nP
          dCt dR dL dSpk dFs dTp dSp tr pm ia rN rD lN lD c1 c2 c3 c4 c5 c6 c7 tp pa sa))
    (storesPtr sretPtr inPtr nextPtr lPtr rPtr : BitVec 64)
    (lCap rCap paCur saCur : Nat) (padMe7 rPad7 : List (BitVec 8))
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (body tape : List (BitVec 8)) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0)
    (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inPtr.toNat + (body.length + 1) ≤ 2 ^ 64) (hbody_le : body.length ≤ 2097152)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hlBnd : lPtr.toNat + lCap ≤ 2 ^ 64) (hpadMe7 : padMe7.length = 7)
    (hrLe : rName.length ≤ rCap) (hr63 : rCap < 2 ^ 63) (hrNe : rPtr ≠ 0#64)
    (hrBnd : rPtr.toNat + rCap ≤ 2 ^ 64) (hrPad7 : rPad7.length = 7)
    (hStack : 96 + m.freeStackNeed + ops.callStack + hops.hrmStack ≤ maxCallee)
    (hAllowPk : ops.allowPksmTryFrom)
    (hDomDec : ∀ pm, pksmParse body = some pm →
      hops.decPrekeyDom tree pm rName rDev lName lDev
        st.identityOwn st.identityPeers st.signed
        st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape)
    (hPanicFs :
      (match pksmParse body with
       | none => false
       | some pm => (hops.decPrekeyEval tree.entries pm rName rDev lName lDev
           st.identityOwn st.identityPeers st.signed
           st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape).isPanic) = true → dqFs = .full)
    (hPhys : ops.tryFromPhys + hops.hrmPhys body.length ≤ paCur)
    (hSlots : ops.tryFromSlots + hops.hrmSlots body.length ≤ saCur)
    (hRet :
      match pksmParse body with
      | none =>
        ∀ (pa' sa' : Nat),
          paCur - (ops.tryFromPhys + hops.hrmPhys body.length) ≤ pa' →
          saCur - (ops.tryFromSlots + hops.hrmSlots body.length) ≤ sa' →
          (CliRunResultOwn pl m.Block sretPtr none ∗
            ptsTo (inPtr + 1#64) dqIn body ∗
            CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
            openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗
            ptsToUninit storesPtr 320 ∗
            ptsToUninit (ab 0) 40 ∗
            ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 32 ∗
            ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 672#64) 40 ∗
            ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
            ptsToUninit (ab 0 + 992#64) 240 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToUninit (ab 0 + 5968#64) 232 ∗ F) ⊢ retPost []
      | some pm =>
        match hops.decPrekeyEval tree.entries pm rName rDev lName lDev
            st.identityOwn st.identityPeers st.signed
            st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape with
        | .panic => True
        | .err =>
          ∀ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
            paCur - (ops.tryFromPhys + hops.hrmPhys body.length) ≤ pa' →
            saCur - (ops.tryFromSlots + hops.hrmSlots body.length) ≤ sa' →
            (CliRunResultOwn pl m.Block sretPtr none ∗
              ptsTo (inPtr + 1#64) dqIn body ∗
              CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
              openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗
              ptsToUninit storesPtr 320 ∗
              ptsToUninit (ab 0) 40 ∗
              ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 32 ∗
              ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 672#64) 40 ∗
              ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
              ptsToUninit (ab 0 + 992#64) 240 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
              ptsToUninit (ab 0 + 5968#64) 232 ∗ F) ⊢ retPost []
        | .ok (pt, c1, c2, c4, c5, c6, c7) =>
          ∀ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
            paCur - (ops.tryFromPhys + hops.hrmPhys body.length) ≤ pa' →
            saCur - (ops.tryFromSlots + hops.hrmSlots body.length) ≤ sa' →
            let st' : StoresState := { st with
              identityOwn := c1, identityPeers := c2,
              kyberOneTime := c4, kyberLastResort := c5,
              oneTime := c6, sessions := c7 }
            (CliRunResultOwn pl m.Block sretPtr (some (st', pt)) ∗
              ptsTo (inPtr + 1#64) dqIn body ∗
              CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
              openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗
              ptsToUninit storesPtr 320 ∗
              ptsToUninit (ab 0) 40 ∗
              ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 32 ∗
              ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 672#64) 40 ∗
              ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
              ptsToUninit (ab 0 + 992#64) 240 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
              ptsToUninit (ab 0 + 5968#64) 232 ∗ F) ⊢ retPost []) :
    (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 552#64) .full rPtr ∗
      ptsTo (ab 0 + 560#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) ∗
      ptsTo rPtr .full rName ∗ VecU8Tail m.Block rCap rPtr .full rName ∗
      ptsToU64 (ab 0 + 608#64) .full (BitVec.ofNat 64 lCap) ∗
      ptsToU64 (ab 0 + 616#64) .full lPtr ∗
      ptsTo (ab 0 + 624#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsTo (inPtr + 1#64) dqIn body ∗
      StoresOwn pl m.Block storesPtr .full st ∗
      CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
      openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap paCur saCur ∗
      (if (match pksmParse body with
           | none => false
           | some pm => (hops.decPrekeyEval tree.entries pm rName rDev lName lDev
               st.identityOwn st.identityPeers st.signed
               st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape).isPanic)
        then abortEnv else emp) ∗
      ptsToUninit sretPtr 344 ∗
      ptsToUninit (ab 0) 40 ∗
      ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 672#64) 40 ∗
      ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
      ptsToUninit (ab 0 + 992#64) 240 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
      ptsToUninit (ab 0 + 5968#64) 232 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 77
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 (ab 0 + 1232#64), Val.int .w64 (ab 0 + 5968#64),
         Val.int .w64 inPtr, Val.int .w64 (BitVec.ofNat 64 (body.length + 1)), Val.int .w64 lPtr] := by
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hAbAl : (ab 0).toNat % 16 = 0 := hAb.2.2.1
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hpl_hrm : CliHrmPlacement pl := hpl.hrm
  have hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl := cliAllLoadedCtx_to_storesDrop hctx
  have hctx_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hLenSub : BitVec.ofNat 64 (body.length + 1) - 1#64 = BitVec.ofNat 64 body.length := by bv_omega
  have hBodyBnd : (inPtr + 1#64).toNat + body.length ≤ 2 ^ 64 := by bv_omega
  dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat prog_pure)
  rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 248) (n := 96) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Call `sym = 32, cc = 2` (`PreKeySignalMessage::try_from`)
  have hOk32 := hPksmTry hAllowPk (ab 0 + 1232#64) (inPtr + 1#64) dqIn body paCur saCur
  refine Entails.trans ?_ (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab)
    (sretPtr := ab 0 + 1232#64) (xs := [inPtr + 1#64, BitVec.ofNat 64 body.length])
    32 2 2 (by dsimp [pksmTryFromSpec]; omega) hOk32 (runSymAddr_32 pl) (by decide)
    (by
      dsimp [ProofLib.V4.envGetList, ProofLib.V4.envGet]
      rw [hLenSub]; rfl)
    rfl
    (fun rb => by
      dsimp only [pksmTryFromSpec, runRegsOfGprs, ProofLib.Arm64.V5.aapcs64GprVals,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; rfl)
    (fun _ _ => rfl))
  dsimp only [pksmTryFromSpec, runRegsOfGprs,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have hTryPure :
      ab 0 + 1232#64 = ab 0 + 1232#64 ∧ inPtr + 1#64 = inPtr + 1#64 ∧
      BitVec.ofNat 64 body.length = BitVec.ofNat 64 body.length ∧
      body.length ≤ 2097152 ∧ (ab 0 + 1232#64).toNat % 8 = 0 ∧ (ab 0 + 1232#64).toNat + 248 ≤ 2 ^ 64 ∧
      (inPtr + 1#64).toNat + body.length ≤ 2 ^ 64 ∧
      ops.tryFromPhys ≤ paCur ∧ ops.tryFromSlots ≤ saCur :=
    ⟨rfl, rfl, rfl, hbody_le, by bv_omega, by bv_omega, hBodyBnd, by omega, by omega⟩
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 248 ∗ ptsTo (inPtr + 1#64) dqIn body ∗ m.Heap paCur saCur) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left hTryPure Entails.rfl) (AtomSep.sepImp_intro ?_)
  dsimp only [runWpOps]
  rw [sepConj_comm]
  refine sepExists_l fun pa1 => sepExists_l fun sa1 => pure_l fun ⟨hPa1, hSa1⟩ => ?_
  simp only [sepConj_assoc]
  -- Split `ab 0 + 672..712` (40 B = 16 + 16 + 8) for B77's stores.
  rw [ptsToUninit_add (addr := ab 0 + 672#64) (m := 16) (n := 24) (by decide),
      ptsToUninit_add (addr := (ab 0 + 672#64) + 16#64) (m := 16) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Case split on `pksmParse body`!
  cases hTry : pksmParse body with
  | none =>
    rw [hTry] at hRet; dsimp only [PreKeySignalMessageOptOwn] at hRet ⊢
    refine sepExists_l fun tail192 => pure_l fun ⟨_, hTail192⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm :
      _ ⊢ SignalProtocolErrorAnyOwn m.Block (ab 0 + 1240#64) .full ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (speAnyOwn_detach m.Block (ab 0 + 1240#64))) ?_
    refine sepExists_l fun wSpe => sepExists_l fun bs40 => pure_l fun ⟨_, hbs40, _, _⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hS40 := ptsTo_split_40_16_16_8 (ab 0 + 1248#64) bs40 hbs40
    have hD40 := ptsTo_split_40_16_16_8 (ab 0 + 672#64) bs40 hbs40
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hS40 hD40
    rw [hS40]
    prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE]
    rw [show ((vecNoneNicheWord + 1#64) == 0#64) = true by decide]
    simp only [↓reduceIte]
    -- Forget `ab 0 + 1232..1480` (248B), `ab 0 + 608..640` (32B), `ab 0 + 560..576` (16B);
    -- recombine `ptsTo (ab 0 + 672#64) .full bs40`; convert `l` & `r` tails to `RawHeapBuf`.
    have hFgt1232 : (ptsToU64 (ab 0 + 1232#64) .full vecNoneNicheWord ∗
        ptsToU64 (ab 0 + 1240#64) .full wSpe ∗
        ptsTo (ab 0 + 1248#64) .full (leBytes128 (word128OfBytesLE (bs40.take 16) 0)) ∗
        ptsTo (ab 0 + 1264#64) .full (leBytes128 (word128OfBytesLE ((bs40.drop 16).take 16) 0)) ∗
        ptsToU64 (ab 0 + 1280#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗
        ptsTo (ab 0 + 1288#64) .full tail192) ⊢ |==> ptsToUninit (ab 0 + 1232#64) 248 := by
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU64 (ab 0 + 1232#64) .full vecNoneNicheWord ∗
          ptsToU64 (ab 0 + 1240#64) .full wSpe ∗
          (ptsTo (ab 0 + 1248#64) .full (leBytes128 (word128OfBytesLE (bs40.take 16) 0)) ∗
            ptsTo (ab 0 + 1264#64) .full (leBytes128 (word128OfBytesLE ((bs40.drop 16).take 16) 0)) ∗
            ptsToU64 (ab 0 + 1280#64) .full (word64OfBytesLE (bs40.drop 32) 0)) ∗
          ptsTo (ab 0 + 1288#64) .full tail192) ?_
      rw [← hS40]
      refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _)
        (sepConj_mono (bupd_forget_u64 _ _)
          (sepConj_mono (bupd_forget_bytes _ _ hbs40) (bupd_forget_bytes _ _ hTail192)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) ?_
      refine Entails.trans (bupd_merge _ _) (bupd_mono ?_)
      have hM1 := uninit_merge_2 (p := ab 0 + 1232#64) (m := 8) (n := 8) (by decide)
      have hM2 := uninit_merge_2 (p := ab 0 + 1232#64) (m := 16) (n := 40) (by decide)
      have hM3 := uninit_merge_2 (p := ab 0 + 1232#64) (m := 56) (n := 192) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM1 hM2 hM3
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8) ∗
          ptsToUninit (ab 0 + 1248#64) 40 ∗ ptsToUninit (ab 0 + 1288#64) 192) ?_
      refine Entails.trans (sepConj_mono_left _ hM1) ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 1232#64) 16 ∗ ptsToUninit (ab 0 + 1248#64) 40) ∗
          ptsToUninit (ab 0 + 1288#64) 192) ?_
      exact Entails.trans (sepConj_mono_left _ hM2) hM3
    have hFgt608 : (ptsToU64 (ab 0 + 608#64) .full (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (ab 0 + 616#64) .full lPtr ∗
        ptsTo (ab 0 + 624#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7)) ⊢
        |==> ptsToUninit (ab 0 + 608#64) 32 := by
      refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _)
        (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_bytes (n := 16) _ _ (by simp [leBytes64, hpadMe7])))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _))
        (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hM1 := uninit_merge_2 (p := ab 0 + 608#64) (m := 8) (n := 8) (by decide)
      have hM2 := uninit_merge_2 (p := ab 0 + 608#64) (m := 16) (n := 16) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM1 hM2
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 608#64) 8 ∗ ptsToUninit (ab 0 + 616#64) 8) ∗
          ptsToUninit (ab 0 + 624#64) 16) ?_
      exact Entails.trans (sepConj_mono_left _ hM1) hM2
    have hFgt560 : ptsTo (ab 0 + 560#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) ⊢
        |==> ptsToUninit (ab 0 + 560#64) 16 :=
      bupd_forget_bytes (n := 16) _ _ (by simp [leBytes64, hrPad7])
    have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost) 116 (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU64 (ab 0 + 1232#64) .full vecNoneNicheWord ∗
            ptsToU64 (ab 0 + 1240#64) .full wSpe ∗
            ptsTo (ab 0 + 1248#64) .full (leBytes128 (word128OfBytesLE (bs40.take 16) 0)) ∗
            ptsTo (ab 0 + 1264#64) .full (leBytes128 (word128OfBytesLE ((bs40.drop 16).take 16) 0)) ∗
            ptsToU64 (ab 0 + 1280#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗
            ptsTo (ab 0 + 1288#64) .full tail192) ∗
          (ptsToU64 (ab 0 + 608#64) .full (BitVec.ofNat 64 lCap) ∗
            ptsToU64 (ab 0 + 616#64) .full lPtr ∗
            ptsTo (ab 0 + 624#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7)) ∗
          ptsTo (ab 0 + 560#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7)) ∗
        (ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName) ∗
        (ptsTo rPtr .full rName ∗ VecU8Tail m.Block rCap rPtr .full rName) ∗
        (ptsTo (ab 0 + 672#64) .full (leBytes128 (word128OfBytesLE (bs40.take 16) 0)) ∗
          ptsTo (ab 0 + 688#64) .full (leBytes128 (word128OfBytesLE ((bs40.drop 16).take 16) 0)) ∗
          ptsToU64 (ab 0 + 704#64) .full (word64OfBytesLE (bs40.drop 32) 0)) ∗ _) ?_
    refine Entails.trans (sepConj_mono
      (sepConj_mono hFgt1232 (sepConj_mono hFgt608 hFgt560))
      (sepConj_mono (bupd_vecTail_to_raw m.Block lCap lPtr lName hlLe hlNe)
        (sepConj_mono (bupd_vecTail_to_raw m.Block rCap rPtr rName hrLe hrNe) Entails.rfl))) ?_
    refine bupd_elim_3 ?_
    refine Entails.trans (by sep_perm : _ ⊢ |==> RawHeapBuf m.Block lCap lPtr ∗
      (|==> RawHeapBuf m.Block rCap rPtr ∗ _)) (bupd_elim_l (Entails.trans (by sep_perm :
        _ ⊢ |==> RawHeapBuf m.Block rCap rPtr ∗ _) (bupd_elim_l ?_)))
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (ab 0 + 672#64) .full (leBytes128 (word128OfBytesLE (bs40.take 16) 0)) ∗
          ptsTo (ab 0 + 688#64) .full (leBytes128 (word128OfBytesLE ((bs40.drop 16).take 16) 0)) ∗
          ptsToU64 (ab 0 + 704#64) .full (word64OfBytesLE (bs40.drop 32) 0)) ∗ _) ?_
    rw [← hD40]
    rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 48) (n := 200) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm)
      (run_b116_ok m wSpe storesPtr sretPtr lPtr rPtr bs40 lCap rCap pa1 sa1 st
        (ptsTo (inPtr + 1#64) dqIn body ∗ CoinsState pl dqTape nextPtr tape ∗
          CliHwStorageInv pl ∗ openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗
          ptsToUninit (ab 0) 40 ∗
          ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 560#64) 16 ∗
          ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 800#64) 48 ∗
          ptsToUninit (ab 0 + 896#64) 16 ∗ ptsToUninit (ab 0 + 992#64) 240 ∗
          ptsToUninit (ab 0 + 1280#64) 200 ∗ ptsToUninit (ab 0 + 1480#64) 96 ∗
          ptsToUninit (ab 0 + 5968#64) 232 ∗ F)
        hpl_d hctx_d hrt hm hAbBnd (by omega) hsret hl63 hr63 hbs40 ?_)
    -- Merge `ab 0 + 1232 (48) + 1280 (200) + 1480 (96) = 344` and forget `544, 552` into `544..576`.
    have hFgt544 : (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗ ptsToUninit (ab 0 + 560#64) 16) ⊢
        |==> ptsToUninit (ab 0 + 544#64) 32 := by
      refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _) (sepConj_mono_left _ (bupd_forget_u64 _ _))) ?_
      refine bupd_elim_l (Entails.trans (by sep_perm : _ ⊢ |==> ptsToUninit (ab 0 + 552#64) 8 ∗ _)
        (bupd_elim_l (Entails.trans ?_ (bupd_intro _))))
      have hM1 := uninit_merge_2 (p := ab 0 + 544#64) (m := 8) (n := 8) (by decide)
      have hM2 := uninit_merge_2 (p := ab 0 + 544#64) (m := 16) (n := 16) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM1 hM2
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 544#64) 8 ∗ ptsToUninit (ab 0 + 552#64) 8) ∗
          ptsToUninit (ab 0 + 560#64) 16) ?_
      exact Entails.trans (sepConj_mono_left _ hM1) hM2
    have hM1232a := uninit_merge_2 (p := ab 0 + 1232#64) (m := 48) (n := 200) (by decide)
    have hM1232b := uninit_merge_2 (p := ab 0 + 1232#64) (m := 248) (n := 96) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM1232a hM1232b
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗ ptsToUninit (ab 0 + 560#64) 16) ∗
        (ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 1280#64) 200) ∗
        ptsToUninit (ab 0 + 1480#64) 96 ∗ _) ?_
    refine Entails.trans (sepConj_mono hFgt544 (sepConj_mono_left _ hM1232a)) (bupd_elim_l ?_)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 1232#64) 248 ∗ ptsToUninit (ab 0 + 1480#64) 96) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hM1232b) ?_
    exact Entails.trans (by sep_perm) (hRet pa1 sa1 (by omega) (by omega))
  | some pm =>
    rw [hTry] at hRet hPanicFs; dsimp only [PreKeySignalMessageOptOwn] at hRet hPanicFs ⊢
    have hPkDom := hDomDec pm hTry
    have hPkSerLen := pksmParse_serialized_len hTry
    -- Detach `PreKeySignalMessageOwn` at `ab 0 + 1232#64` (248 B)
    refine Entails.trans (sepConj_mono_left _ (pksmOwn_detach m.Block (ab 0 + 1232#64) pm pm.message.addresses)) ?_
    refine sepExists_l fun pqCap => sepExists_l fun bs248 =>
      pure_l fun ⟨_, hbs248, hpq63, hw0Eq⟩ => ?_
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
            w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30,
            hw0Def, hFlat⟩ := bs248_to_31words bs248 hbs248
    have hw0Cap : w0 = BitVec.ofNat 64 pqCap := hw0Def.trans hw0Eq
    have hS248 := ptsTo_248_b77_layout (ab 0 + 1232#64)
      w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
      w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hS248
    rw [← hFlat, hS248]
    prog_steps_block
    dsimp only [ProofLib.V4.Val.encodeLE]
    have hw0NotNeg1 : (w0 + 1#64 == 0#64) = false := by
      rw [hw0Cap]; apply beq_false_of_ne; intro h; bv_omega
    simp only [hw0NotNeg1, Bool.false_eq_true, ↓reduceIte]
    -- Forget `ab 0 + 1232..1288` (56B = w0, w1, (w2,w3), (w4,w5), w6) before `run_b78_to_b80_call_ok`!
    have hFgt1232_56 : (ptsToU64 (ab 0 + 1232#64) .full w0 ∗
        ptsToU64 (ab 0 + 1240#64) .full w1 ∗
        ptsTo (ab 0 + 1248#64) .full (leBytes128 (w3 ++ w2)) ∗
        ptsTo (ab 0 + 1264#64) .full (leBytes128 (w5 ++ w4)) ∗
        ptsToU64 (ab 0 + 1280#64) .full w6) ⊢ |==> ptsToUninit (ab 0 + 1232#64) 56 := by
      have hB := bupd_forget_uninit_block_16s (ab 0 + 1248#64) [w3 ++ w2, w5 ++ w4] (by simp)
      simp only [ptsTo16s, List.length_cons, List.length_nil, Nat.zero_add,
        Nat.reduceAdd, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp] at hB
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
          (ptsTo (ab 0 + 1248#64) .full (leBytes128 (w3 ++ w2)) ∗
            ptsTo (ab 0 + 1264#64) .full (leBytes128 (w5 ++ w4))) ∗
          ptsToU64 (ab 0 + 1280#64) .full w6) ?_
      refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _)
        (sepConj_mono (bupd_forget_u64 _ _) (sepConj_mono hB (bupd_forget_u64 _ _)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) ?_
      refine Entails.trans (bupd_merge _ _) (bupd_mono ?_)
      have hM1 := uninit_merge_2 (p := ab 0 + 1232#64) (m := 8) (n := 8) (by decide)
      have hM2 := uninit_merge_2 (p := ab 0 + 1232#64) (m := 16) (n := 32) (by decide)
      have hM3 := uninit_merge_2 (p := ab 0 + 1232#64) (m := 48) (n := 8) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM1 hM2 hM3
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8) ∗
          ptsToUninit (ab 0 + 1248#64) 32 ∗ ptsToUninit (ab 0 + 1280#64) 8) ?_
      refine Entails.trans (sepConj_mono_left _ hM1) ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 1232#64) 16 ∗ ptsToUninit (ab 0 + 1248#64) 32) ∗
          ptsToUninit (ab 0 + 1280#64) 8) ?_
      exact Entails.trans (sepConj_mono_left _ hM2) hM3
    have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost) 78 (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full w0 ∗
          ptsToU64 (ab 0 + 1240#64) .full w1 ∗
          ptsTo (ab 0 + 1248#64) .full (leBytes128 (w3 ++ w2)) ∗
          ptsTo (ab 0 + 1264#64) .full (leBytes128 (w5 ++ w4)) ∗
          ptsToU64 (ab 0 + 1280#64) .full w6) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hFgt1232_56) (bupd_elim_l ?_)
    -- Run abstract `B78 -> B79 -> B80 (pre-call)`!
    refine Entails.trans (by sep_perm)
      (run_b78_to_b80_call_ok storesPtr sretPtr (BitVec.ofNat 64 lCap) lPtr
        w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
        w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 _ hw0NotNeg1 ?_)
    -- Reattach `PreKeySignalMessageOwn` at `ab 0 + 1232#64`!
    rw [hFlat]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (ab 0 + 1232#64) .full bs248 ∗ PksmDetached m.Block pm pm.message.addresses bs248) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (pksmOwn_reattach m.Block (by bv_omega))) ?_
    -- Borrow `remote` (`544`) and `local` (`608`) with `dqHalf`!
    have hRemBorrow :
        (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗
          ptsTo (ab 0 + 560#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) ∗
          ptsTo rPtr .full rName ∗ VecU8Tail m.Block rCap rPtr .full rName) ⊢
        CliAddressOwn m.Block (ab 0 + 544#64) dqHalf rName rDev ∗
        (ptsToU64 (ab 0 + 544#64) dqHalf (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 544#64 + 8#64) dqHalf rPtr ∗
          ptsTo (ab 0 + 544#64 + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) ∗
          (if rCap = 0 then emp else ptsTo rPtr dqHalf rName) ∗
          VecU8Tail m.Block rCap rPtr .full rName) := by
      have h := cliAddressOwn_borrow_half m.Block (dst := ab 0 + 544#64) (dev := rDev)
        (by bv_omega) hrLe hr63 hrNe hrBnd hrPad7
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
      exact h
    have hLocBorrow :
        (ptsToU64 (ab 0 + 608#64) .full (BitVec.ofNat 64 lCap) ∗
          ptsToU64 (ab 0 + 616#64) .full lPtr ∗
          ptsTo (ab 0 + 624#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName) ⊢
        CliAddressOwn m.Block (ab 0 + 608#64) dqHalf lName lDev ∗
        (ptsToU64 (ab 0 + 608#64) dqHalf (BitVec.ofNat 64 lCap) ∗
          ptsToU64 (ab 0 + 608#64 + 8#64) dqHalf lPtr ∗
          ptsTo (ab 0 + 608#64 + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
          (if lCap = 0 then emp else ptsTo lPtr dqHalf lName) ∗
          VecU8Tail m.Block lCap lPtr .full lName) := by
      have h := cliAddressOwn_borrow_half m.Block (dst := ab 0 + 608#64) (dev := lDev)
        (by bv_omega) hlLe hl63 hlNe hlBnd hpadMe7
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
      exact h
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗
          ptsTo (ab 0 + 560#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) ∗
          ptsTo rPtr .full rName ∗ VecU8Tail m.Block rCap rPtr .full rName) ∗
        (ptsToU64 (ab 0 + 608#64) .full (BitVec.ofNat 64 lCap) ∗
          ptsToU64 (ab 0 + 616#64) .full lPtr ∗
          ptsTo (ab 0 + 624#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName) ∗
        StoresOwn pl m.Block storesPtr .full st ∗ _) ?_
    refine Entails.trans (sepConj_mono hRemBorrow (sepConj_mono hLocBorrow Entails.rfl)) ?_
    refine Entails.trans (by sep_perm : _ ⊢ StoresOwn pl m.Block storesPtr .full st ∗ _) ?_
    unfold StoresOwn
    refine Entails.trans (sepConj_mono_left _ (pure_sepConj_elim_left fun _ => Entails.rfl)) ?_
    -- Call `sym = 36, cc = 14` (`libsignal_cli_handshake::decrypt_prekey`) via `run_wp_abi_sret_atSp`!
    have hSym22 := runSymAddr_22 pl
    have hSym23 := runSymAddr_23 pl
    have hSym33 := runSymAddr_33 pl
    have hSym34 := runSymAddr_34 pl
    have hSym35 := runSymAddr_35 pl
    rw [hSym33, hSym34, hSym35]
    have hOk36 := hDecPk (ab 0 + 800#64) (ab 0 + 1232#64) (ab 0 + 544#64) (ab 0 + 608#64)
      (storesPtr + 240#64) storesPtr (storesPtr + 200#64) (storesPtr + 80#64) (storesPtr + 120#64)
      nextPtr .full dqHalf dqHalf .full dqFs dqTape .full
      tree pm pm.message.addresses rName rDev lName lDev
      st.identityOwn st.identityPeers st.signed st.kyberOneTime st.kyberLastResort st.oneTime st.sessions
      tape pa1 sa1
    refine Entails.trans ?_ (run_wp_abi_sret_atSp (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab)
      (sretPtr := ab 0 + 800#64)
      (xs := [ab 0 + 1232#64, ab 0 + 544#64, ab 0 + 608#64,
        storesPtr + 240#64, pl.atomAddr sessionStoreVtAtom.id,
        storesPtr, pl.atomAddr identityStoreVtAtom.id, storesPtr + 200#64])
      36 14 8 (by dsimp [handshakeDecryptPrekeySpec]; omega) hOk36 (runSymAddr_36 pl) (by decide)
      (by
        dsimp [ProofLib.V4.envGetList, ProofLib.V4.envGet]
        rw [hSym22, hSym23]; rfl)
      rfl
      (fun rb => by
        dsimp only [handshakeDecryptPrekeySpec, runRegsOfSretAtSp, ProofLib.Arm64.V5.aapcs64GprVals,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; rfl)
      (fun _ _ => rfl))
    dsimp only [handshakeDecryptPrekeySpec, runRegsOfSretAtSp,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    have hDecPure :
        ab 0 + 800#64 = ab 0 + 800#64 ∧ ab 0 + 1232#64 = ab 0 + 1232#64 ∧
        ab 0 + 544#64 = ab 0 + 544#64 ∧ ab 0 + 608#64 = ab 0 + 608#64 ∧
        storesPtr + 240#64 = storesPtr + 240#64 ∧
        pl.atomAddr sessionStoreVtAtom.id = pl.atomAddr sessionStoreVtAtom.id ∧
        storesPtr = storesPtr ∧
        pl.atomAddr identityStoreVtAtom.id = pl.atomAddr identityStoreVtAtom.id ∧
        storesPtr + 200#64 = storesPtr + 200#64 ∧
        ab 0 + 800#64 ≠ 0#64 ∧ (ab 0 + 800#64).toNat % 8 = 0 ∧ (ab 0 + 800#64).toNat + 48 ≤ 2 ^ 64 ∧
        ab 0 + 1232#64 ≠ 0#64 ∧ (ab 0 + 1232#64).toNat % 8 = 0 ∧
        ab 0 + 544#64 ≠ 0#64 ∧ (ab 0 + 544#64).toNat % 8 = 0 ∧
        ab 0 + 608#64 ≠ 0#64 ∧ (ab 0 + 608#64).toNat % 8 = 0 ∧
        storesPtr + 240#64 ≠ 0#64 ∧ (storesPtr + 240#64).toNat % 8 = 0 ∧
        storesPtr ≠ 0#64 ∧ storesPtr.toNat % 8 = 0 ∧ storesPtr.toNat + 80 ≤ 2 ^ 64 ∧
        storesPtr + 200#64 ≠ 0#64 ∧ (storesPtr + 200#64).toNat % 8 = 0 ∧
        storesPtr + 80#64 ≠ 0#64 ∧ (storesPtr + 80#64).toNat % 8 = 0 ∧
        storesPtr + 120#64 ≠ 0#64 ∧ (storesPtr + 120#64).toNat % 8 = 0 ∧ (storesPtr + 120#64).toNat + 80 ≤ 2 ^ 64 ∧
        pm.message.addresses = pm.message.addresses ∧
        ((hops.decPrekeyEval tree.entries pm rName rDev lName lDev
            st.identityOwn st.identityPeers st.signed st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape).isPanic = true → dqFs = .full) ∧
        hops.decPrekeyDom tree pm rName rDev lName lDev
          st.identityOwn st.identityPeers st.signed st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape ∧
        hops.hrmPhys pm.serialized.length ≤ pa1 ∧ hops.hrmSlots pm.serialized.length ≤ sa1 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       run_ab0_add_ne_zero hAb (by omega) 800 (by decide), by bv_omega, by bv_omega,
       run_ab0_add_ne_zero hAb (by omega) 1232 (by decide), by bv_omega,
       run_ab0_add_ne_zero hAb (by omega) 544 (by decide), by bv_omega,
       run_ab0_add_ne_zero hAb (by omega) 608 (by decide), by bv_omega,
       by bv_omega, by bv_omega, hstores_nz, hstores_al, by omega,
       by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
       rfl, hPanicFs, hPkDom, by rw [hPkSerLen]; omega, by rw [hPkSerLen]; omega⟩
    have hKpk40 : (storesPtr + 120#64) + 40#64 = storesPtr + 160#64 := by bv_omega
    rw [hKpk40]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 800#64) 48 ∗
        ptsTo (ab 0) .full
          (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 80#64) ++
           leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 120#64) ++
           leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) ∗
        PreKeySignalMessageOwn m.Block (ab 0 + 1232#64) .full pm pm.message.addresses ∗
        CliAddressOwn m.Block (ab 0 + 544#64) dqHalf rName rDev ∗
        CliAddressOwn m.Block (ab 0 + 608#64) dqHalf lName lDev ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block storesPtr 1#64 0 .full st.identityOwn ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full st.identityPeers ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 80#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 120#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 160#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 200#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 240#64)
          (pl.atomAddr cst8Atom.id) 8 .full st.sessions ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗
        AtomSep.fsTreeOwn dqFs tree ∗ m.Heap pa1 sa1 ∗
        (if (hops.decPrekeyEval tree.entries pm rName rDev lName lDev
            st.identityOwn st.identityPeers st.signed st.kyberOneTime st.kyberLastResort
            st.oneTime st.sessions tape).isPanic then abortEnv else emp)) ∗ _) ?_
    refine sepConj_mono (pure_sepConj_intro_left hDecPure Entails.rfl) (AtomSep.sepImp_intro ?_)
    -- Shared post-`decrypt_prekey` tail: drop `PKSM` (`sym=37`), forget `ab 0 + 0..40`, rejoin `r` & `l`, call `run_b102_ok`!
    suffices hAfterDec : ∀ (optPt : Option (List (BitVec 8))) (pa2 sa2 : Nat)
        (c1 c2 c4 c5 c6 c7 : List (List (BitVec 8) × List (BitVec 8)))
        (np' : BitVec 64) (tp' : List (BitVec 8)),
        let st' : StoresState := { st with
          identityOwn := c1, identityPeers := c2,
          kyberOneTime := c4, kyberLastResort := c5,
          oneTime := c6, sessions := c7 }
        ((CliRunResultOwn pl m.Block sretPtr (optPt.map fun pt => (st', pt)) ∗
          ptsTo (inPtr + 1#64) dqIn body ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
          openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗
          ptsToUninit storesPtr 320 ∗
          ptsToUninit (ab 0) 40 ∗
          ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 32 ∗
          ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 672#64) 40 ∗
          ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
          ptsToUninit (ab 0 + 992#64) 240 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
          ptsToUninit (ab 0 + 5968#64) 232 ∗ F) ⊢ retPost []) →
        (LibsignalBinary.Proofs.Cli.ExtDepsTypes.PollReadyVecResultOwn m.Block (ab 0 + 800#64) optPt ∗
          ptsTo (ab 0) .full
            (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 80#64) ++
             leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 120#64) ++
             leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) ∗
          PreKeySignalMessageOwn m.Block (ab 0 + 1232#64) .full pm pm.message.addresses ∗
          CliAddressOwn m.Block (ab 0 + 544#64) dqHalf rName rDev ∗
          CliAddressOwn m.Block (ab 0 + 608#64) dqHalf lName lDev ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block storesPtr 1#64 0 .full c1 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 80#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 120#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full c4 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 160#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full c5 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 200#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full c6 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 240#64)
            (pl.atomAddr cst8Atom.id) 8 .full c7 ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗
          AtomSep.fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗
          (ptsToU64 (ab 0 + 544#64) dqHalf (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (ab 0 + 544#64 + 8#64) dqHalf rPtr ∗
            ptsTo (ab 0 + 544#64 + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) ∗
            (if rCap = 0 then emp else ptsTo rPtr dqHalf rName) ∗
            VecU8Tail m.Block rCap rPtr .full rName) ∗
          (ptsToU64 (ab 0 + 608#64) dqHalf (BitVec.ofNat 64 lCap) ∗
            ptsToU64 (ab 0 + 608#64 + 8#64) dqHalf lPtr ∗
            ptsTo (ab 0 + 608#64 + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
            (if lCap = 0 then emp else ptsTo lPtr dqHalf lName) ∗
            VecU8Tail m.Block lCap lPtr .full lName) ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 280#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir ∗
          ptsTo (inPtr + 1#64) dqIn body ∗ ptsToUninit sretPtr 344 ∗
          ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 672#64) 40 ∗
          ptsToUninit (ab 0 + 896#64) 16 ∗ ptsToUninit (ab 0 + 992#64) 240 ∗
          ptsToUninit (ab 0 + 1480#64) 96 ∗ ptsToUninit (ab 0 + 5968#64) 232 ∗ F) ⊢ _ by
      rw [sepConj_comm]
      cases hEv : hops.decPrekeyEval tree.entries pm rName rDev lName lDev
          st.identityOwn st.identityPeers st.signed st.kyberOneTime st.kyberLastResort
          st.oneTime st.sessions tape with
      | panic =>
        dsimp only; exact pure_sepConj_elim_left fun hF => False.elim hF
      | err =>
        rw [hEv] at hRet; dsimp only at hRet ⊢
        refine sepExists_l fun pa2 => sepExists_l fun sa2 =>
          sepExists_l fun c1 => sepExists_l fun c2 => sepExists_l fun c4 =>
          sepExists_l fun c5 => sepExists_l fun c6 => sepExists_l fun c7 =>
          sepExists_l fun np' => sepExists_l fun tp' => pure_l fun ⟨hPa2, hSa2⟩ => ?_
        rw [hPkSerLen] at hPa2 hSa2
        exact Entails.trans (by sep_perm) (hAfterDec none pa2 sa2 c1 c2 c4 c5 c6 c7 np' tp' (hRet pa2 sa2 np' tp' (by omega) (by omega)))
      | ok res =>
        rcases res with ⟨pt, c1, c2, c4, c5, c6, c7⟩
        rw [hEv] at hRet; dsimp only at hRet ⊢
        refine sepExists_l fun pa2 => sepExists_l fun sa2 =>
          sepExists_l fun np' => sepExists_l fun tp' => pure_l fun ⟨hPa2, hSa2⟩ => ?_
        rw [hPkSerLen] at hPa2 hSa2
        exact Entails.trans (by sep_perm) (hAfterDec (some pt) pa2 sa2 c1 c2 c4 c5 c6 c7 np' tp' (hRet pa2 sa2 np' tp' (by omega) (by omega)))
    intro optPt pa2 sa2 c1 c2 c4 c5 c6 c7 np' tp' st' hGoal
    dsimp only [runWpOps]; v5_ipm_do (repeat prog_pure)
    -- Call `sym = 37, cc = 7` (`drop_glue<PreKeySignalMessage>`)!
    have hOk37 := cli_drop_glue_pre_key_signal_message_atom_ok m (ab 0 + 1232#64) pm pm.message.addresses
      pa2 sa2 hpl_d hctx_d hrt hm
    refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab) (xs := [ab 0 + 1232#64])
      37 7 1 (by dsimp [dropGluePreKeySignalMessageSpec]; omega) hOk37 (runSymAddr_37 pl) (by decide)
      rfl rfl
      (fun rb => by
        dsimp only [dropGluePreKeySignalMessageSpec, runRegsOfGprs, ProofLib.Arm64.V5.aapcs64GprVals,
          List.getD, List.getElem?_cons_zero, Option.getD]; rfl)
      (fun _ _ => rfl))
    dsimp only [dropGluePreKeySignalMessageSpec, runRegsOfGprs,
      List.getD, List.getElem?_cons_zero, Option.getD]
    refine Entails.trans (by sep_perm :
      _ ⊢ (PreKeySignalMessageOwn m.Block (ab 0 + 1232#64) .full pm pm.message.addresses ∗ m.Heap pa2 sa2) ∗ _) ?_
    refine sepConj_mono (pure_sepConj_intro_left rfl Entails.rfl) (AtomSep.sepImp_intro ?_)
    dsimp only [runWpOps, wpOps]; prog_term
    -- Rejoin `remote` (`544`, keeping header words) and `local` (`608`, forgetting header) halves, and forget `ab 0 + 0..40`!
    have hRemRe := bupd_cliAddressOwn_rejoin_keep_hdr m.Block (dst := ab 0 + 544#64)
      (cap := rCap) (bufPtr := rPtr) (name := rName) (dev := rDev) (pad7 := rPad7) hrLe hr63 hrNe hrPad7
    have hLocRe := bupd_cliAddressOwn_rejoin_half m.Block (dst := ab 0 + 608#64)
      (cap := lCap) (bufPtr := lPtr) (name := lName) (dev := lDev) (pad7 := padMe7) hlLe hl63 hlNe hpadMe7
    have hFgt0 : ptsTo (ab 0) .full
        (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 80#64) ++
         leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 120#64) ++
         leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)) ⊢ |==> ptsToUninit (ab 0) 40 :=
      bupd_forget_bytes (n := 40) (ab 0) _ (by simp [leBytes64])
    have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost) 102 (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ ((CliAddressOwn m.Block (ab 0 + 544#64) dqHalf rName rDev ∗
            ptsToU64 (ab 0 + 544#64) dqHalf (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (ab 0 + 544#64 + 8#64) dqHalf rPtr ∗
            ptsTo (ab 0 + 544#64 + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) ∗
            (if rCap = 0 then emp else ptsTo rPtr dqHalf rName) ∗
            VecU8Tail m.Block rCap rPtr .full rName) ∗
          (CliAddressOwn m.Block (ab 0 + 608#64) dqHalf lName lDev ∗
            ptsToU64 (ab 0 + 608#64) dqHalf (BitVec.ofNat 64 lCap) ∗
            ptsToU64 (ab 0 + 608#64 + 8#64) dqHalf lPtr ∗
            ptsTo (ab 0 + 608#64 + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
            (if lCap = 0 then emp else ptsTo lPtr dqHalf lName) ∗
            VecU8Tail m.Block lCap lPtr .full lName) ∗
          ptsTo (ab 0) .full
            (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 80#64) ++
             leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 (storesPtr + 120#64) ++
             leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id))) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono hRemRe (sepConj_mono hLocRe hFgt0)))
      (bupd_elim_3 ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hM1232 : (ptsToUninit (ab 0 + 1232#64) 248 ∗ ptsToUninit (ab 0 + 1480#64) 96) ⊢
        ptsToUninit (ab 0 + 1232#64) 344 := by
      have h := uninit_merge_2 (p := ab 0 + 1232#64) (m := 248) (n := 96) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
    have hSt' : (LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block storesPtr 1#64 0 .full c1 ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 80#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 120#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full c4 ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 160#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full c5 ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 200#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full c6 ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 240#64)
          (pl.atomAddr cst8Atom.id) 8 .full c7 ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 280#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir) ⊢
        StoresOwn pl m.Block storesPtr .full st' := by
      unfold StoresOwn; exact pure_sepConj_intro_left hstores Entails.rfl
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 1232#64) 248 ∗ ptsToUninit (ab 0 + 1480#64) 96) ∗
        (LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block storesPtr 1#64 0 .full c1 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 80#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 120#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full c4 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 160#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full c5 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 200#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full c6 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 240#64)
            (pl.atomAddr cst8Atom.id) 8 .full c7 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 280#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir) ∗ _) ?_
    refine Entails.trans (sepConj_mono hM1232 (sepConj_mono_left _ hSt')) ?_
    refine Entails.trans (by sep_perm)
      (run_b102_ok m storesPtr sretPtr lPtr rPtr lCap rCap pa2 sa2 st' optPt
        (ptsTo (inPtr + 1#64) dqIn body ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
          openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗
          ptsToUninit (ab 0) 40 ∗
          ptsToUninit (ab 0 + 560#64) 16 ∗ ptsToUninit (ab 0 + 608#64) 32 ∗
          ptsToUninit (ab 0 + 672#64) 40 ∗ ptsToUninit (ab 0 + 992#64) 240 ∗
          ptsToUninit (ab 0 + 5968#64) 232 ∗ F)
        hpl_hrm hpl_d hctx_d hctx_mc hrt hm hAbBnd hsret hstores (by omega) hl63 hr63 ?_)
    have hFgt544 : (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗ ptsToUninit (ab 0 + 560#64) 16) ⊢
        |==> ptsToUninit (ab 0 + 544#64) 32 := by
      refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _) (sepConj_mono_left _ (bupd_forget_u64 _ _))) ?_
      refine bupd_elim_l (Entails.trans (by sep_perm : _ ⊢ |==> ptsToUninit (ab 0 + 552#64) 8 ∗ _)
        (bupd_elim_l (Entails.trans ?_ (bupd_intro _))))
      have hM1 := uninit_merge_2 (p := ab 0 + 544#64) (m := 8) (n := 8) (by decide)
      have hM2 := uninit_merge_2 (p := ab 0 + 544#64) (m := 16) (n := 16) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM1 hM2
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 544#64) 8 ∗ ptsToUninit (ab 0 + 552#64) 8) ∗
          ptsToUninit (ab 0 + 560#64) 16) ?_
      exact Entails.trans (sepConj_mono_left _ hM1) hM2
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗ ptsToUninit (ab 0 + 560#64) 16) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hFgt544) (bupd_elim_l ?_)
    exact Entails.trans (by sep_perm) hGoal

/-! ## 5. Public `Call::Recv` Entry Theorems (`B62`) -/

public section

/-- `B62 -> B70 -> B132 -> (B307 | B133 -> B306) -> B308`: `Call::Recv` when `me = none`. -/
theorem run_b62_recv_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (sretPtr callPtr storesPtr inPtr inLen lPtr : BitVec 64)
    (pa sa : Nat) (rName : List (BitVec 8)) (rDev : BitVec 8)
    (st : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hRet : (CliRunResultOwn pl m.Block sretPtr none ∗ m.Heap pa sa ∗
        ptsToUninit (callPtr + 8#64) 32 ∗ ptsToUninit storesPtr 320 ∗
        ptsToUninit (ab 0 + 544#64) 32 ∗ F) ⊢ retPost []) :
    (CliAddressOwn m.Block (callPtr + 8#64) .full rName rDev ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗
      ptsToUninit sretPtr 344 ∗ ptsToUninit (ab 0 + 544#64) 32 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 62
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 vecNoneNicheWord,
         Val.int .w64 callPtr, Val.int .w64 (ab 0 + 1232#64), Val.int .w64 (ab 0 + 5968#64),
         Val.int .w64 inPtr, Val.int .w64 inLen, Val.int .w64 lPtr] := by
  dsimp only [runWpBlock]
  refine Entails.trans (sepConj_mono_left _ (cliAddressOwn_split_w128 m.Block (callPtr + 8#64) rName rDev)) ?_
  refine sepExists_l fun rCap => sepExists_l fun rPtr => sepExists_l fun rPad7 =>
    pure_l fun ⟨_, hrLe, hr63, hrNe, _, hrPad7⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := ab 0 + 544#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h16 := ptsTo_pair64 (callPtr + 8#64) (BitVec.ofNat 64 rCap) rPtr
  have hTail := (leBytes128_word128_exact (bs := leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7)
    (by simp [leBytes64, hrPad7])).symm
  rw [hTail]
  prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  dsimp only [ProofLib.V4.Val.encodeLE, wpOps]; prog_term
  rw [show ((vecNoneNicheWord + 1#64) == 0#64) = true by decide]
  simp only [↓reduceIte]
  have hSplit544 : ptsTo (ab 0 + 544#64) .full (leBytes128 (rPtr ++ BitVec.ofNat 64 rCap)) =
      ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 552#64) .full rPtr := by
    rw [← ptsTo_pair64 (ab 0 + 544#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hCallUninit : (ptsToU128 (callPtr + 8#64) .full (rPtr ++ BitVec.ofNat 64 rCap) ∗
      ptsTo (callPtr + 24#64) .full (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) 0))) ⊢
      |==> ptsToUninit (callPtr + 8#64) 32 := by
    dsimp only [ptsToU128]
    refine Entails.trans (sepConj_mono (bupd_forget_bytes (n := 16) _ _ (AtomSep.byteLen_leBytes128 _))
      (bupd_forget_bytes (n := 16) _ _ (AtomSep.byteLen_leBytes128 _)))
      (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    have hM := uninit_merge_2 (p := callPtr + 8#64) (m := 16) (n := 16) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM; exact hM
  have hFgt560 : ptsTo (ab 0 + 560#64) .full
      (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) 0)) ⊢
      |==> ptsToUninit (ab 0 + 560#64) 16 :=
    bupd_forget_bytes (n := 16) _ _ (AtomSep.byteLen_leBytes128 _)
  have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost) 70 (by decide)
  rw [hSplit544]
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsToU128 (callPtr + 8#64) .full (rPtr ++ BitVec.ofNat 64 rCap) ∗
          ptsTo (callPtr + 24#64) .full (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) 0))) ∗
        (ptsTo rPtr .full rName ∗ VecU8Tail m.Block rCap rPtr .full rName) ∗
        ptsTo (ab 0 + 560#64) .full (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) 0))) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (sepConj_mono hCallUninit (sepConj_mono (bupd_vecTail_to_raw m.Block rCap rPtr rName hrLe hrNe) hFgt560)))
    (bupd_elim_3 ?_)
  refine Entails.trans (by sep_perm)
    (run_b70_ok m storesPtr sretPtr rPtr rCap pa sa st
      (ptsToUninit (callPtr + 8#64) 32 ∗ ptsToUninit (ab 0 + 560#64) 16 ∗ F)
      hpl_d hctx_d hrt hm hStack hsret hr63 ?_)
  have hFgt544 : (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 552#64) .full rPtr ∗ ptsToUninit (ab 0 + 560#64) 16) ⊢
      |==> ptsToUninit (ab 0 + 544#64) 32 := by
    refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _) (sepConj_mono_left _ (bupd_forget_u64 _ _))) ?_
    refine bupd_elim_l (Entails.trans (by sep_perm : _ ⊢ |==> ptsToUninit (ab 0 + 552#64) 8 ∗ _)
      (bupd_elim_l (Entails.trans ?_ (bupd_intro _))))
    have hM1 := uninit_merge_2 (p := ab 0 + 544#64) (m := 8) (n := 8) (by decide)
    have hM2 := uninit_merge_2 (p := ab 0 + 544#64) (m := 16) (n := 16) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM1 hM2
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 544#64) 8 ∗ ptsToUninit (ab 0 + 552#64) 8) ∗
        ptsToUninit (ab 0 + 560#64) 16) ?_
    exact Entails.trans (sepConj_mono_left _ hM1) hM2
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗ ptsToUninit (ab 0 + 560#64) 16) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hFgt544) (bupd_elim_l ?_)
  exact Entails.trans (by sep_perm) hRet

set_option maxHeartbeats 800000 in
/-- `B62 -> B63 -> (B130 | B64 -> (B77 | B65 -> (B130 | B66)))`:
    `Call::Recv` when `me = some (lName, lDev)`. -/
theorem run_b62_recv_some_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (hSmTry : ∀ sr sl dq bs pa sa, ops.signalMsgTryFromDom bs →
      AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
        (signalMessageTryFromSpec m.Heap m.Block sr sl dq bs pa sa
          ops.tryFromPhys ops.tryFromSlots ops.callStack ops.signalMsgTryFromEval))
    (hPksmTry : ops.allowPksmTryFrom → ∀ sr sl dq bs pa sa,
      AbiCallOk onExit (pl.symAddr pksmTryFromSym) ctx
        (pksmTryFromSpec m.Heap m.Block sr sl dq bs pa sa ops.tryFromPhys ops.tryFromSlots ops.callStack))
    (hDecSig : ∀ sr smP rP lP sP iP nP dSm dR dL dFs dTp tr sm smA rN rD lN lD c1 c2 c3 tp pa sa,
      AbiCallOk onExit (pl.symAddr ratchetDecryptSignalSym) ctx
        (ratchetDecryptSignalSpec m hops abortEnv sr smP rP lP sP iP nP dSm dR dL dFs dTp tr
          sm smA rN rD lN lD c1 c2 c3 tp pa sa))
    (hDecPk : ∀ sr ctP rP lP sP iP oP spkP kpkP nP dCt dR dL dSpk dFs dTp dSp tr pm ia rN rD lN lD
        c1 c2 c3 c4 c5 c6 c7 tp pa sa,
      AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
        (handshakeDecryptPrekeySpec m hops abortEnv sr ctP rP lP sP iP oP spkP kpkP nP
          dCt dR dL dSpk dFs dTp dSp tr pm ia rN rD lN lD c1 c2 c3 c4 c5 c6 c7 tp pa sa))
    (sretPtr callPtr storesPtr inPtr nextPtr lPtr : BitVec 64)
    (lCap paCur saCur : Nat) (padMe7 : List (BitVec 8))
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (input tape : List (BitVec 8)) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0)
    (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inPtr.toNat + input.length ≤ 2 ^ 64) (hin_le : input.length ≤ 2097152)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hlBnd : lPtr.toNat + lCap ≤ 2 ^ 64) (hpadMe7 : padMe7.length = 7)
    (hStack : 96 + m.freeStackNeed + ops.callStack + hops.hrmStack ≤ maxCallee)
    (hDom :
      match input with
      | [] => True
      | tagB :: body =>
        if tagB = 2#8 then
          ops.signalMsgTryFromDom body ∧
          ∀ sm, ops.signalMsgTryFromEval body = .ok sm →
            hops.decSignalDom tree sm rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape
        else if tagB = 3#8 then
          ops.allowPksmTryFrom ∧
          ∀ pm, pksmParse body = some pm →
            hops.decPrekeyDom tree pm rName rDev lName lDev
              st.identityOwn st.identityPeers st.signed
              st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape
        else True)
    (hPanicFs :
      (match input with
       | [] => false
       | tagB :: body =>
         if tagB = 2#8 then
           match ops.signalMsgTryFromEval body with
           | .error _ => false
           | .ok sm => (hops.decSignalEval tree.entries sm rName rDev lName lDev
               st.identityOwn st.identityPeers st.sessions tape).isPanic
         else if tagB = 3#8 then
           match pksmParse body with
           | none => false
           | some pm => (hops.decPrekeyEval tree.entries pm rName rDev lName lDev
               st.identityOwn st.identityPeers st.signed
               st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape).isPanic
         else false) = true → dqFs = .full)
    (hPhys : ops.tryFromPhys + hops.hrmPhys (input.length - 1) ≤ paCur)
    (hSlots : ops.tryFromSlots + hops.hrmSlots (input.length - 1) ≤ saCur)
    (hRet :
      match (match input with
        | [] => .err
        | tagB :: body =>
          if tagB = 2#8 then
            match ops.signalMsgTryFromEval body with
            | .error _ => .err
            | .ok sm =>
              match hops.decSignalEval tree.entries sm rName rDev lName lDev
                  st.identityOwn st.identityPeers st.sessions tape with
              | .panic => .panic
              | .err => .err
              | .ok (pt, c1, c2, c3) =>
                .ok ({ st with identityOwn := c1, identityPeers := c2, sessions := c3 }, pt)
          else if tagB = 3#8 then
            match pksmParse body with
            | none => .err
            | some pm =>
              match hops.decPrekeyEval tree.entries pm rName rDev lName lDev
                  st.identityOwn st.identityPeers st.signed
                  st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape with
              | .panic => .panic
              | .err => .err
              | .ok (pt, c1, c2, c4, c5, c6, c7) =>
                .ok ({ st with
                  identityOwn := c1, identityPeers := c2,
                  kyberOneTime := c4, kyberLastResort := c5,
                  oneTime := c6, sessions := c7 }, pt)
          else .err : LibsignalBinary.Proofs.Cli.HrmSpecs.HrmEval (StoresState × List (BitVec 8))) with
      | .panic => True
      | .err =>
        ∀ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
          paCur - (ops.tryFromPhys + hops.hrmPhys (input.length - 1)) ≤ pa' →
          saCur - (ops.tryFromSlots + hops.hrmSlots (input.length - 1)) ≤ sa' →
          (CliRunResultOwn pl m.Block sretPtr none ∗
            ptsTo inPtr dqIn input ∗
            CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
            openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗
            ptsToUninit (callPtr + 8#64) 32 ∗ ptsToUninit storesPtr 320 ∗
            ptsToUninit (ab 0) 40 ∗
            ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
            ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 32 ∗
            ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 672#64) 40 ∗
            ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
            ptsToUninit (ab 0 + 992#64) 240 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToUninit (ab 0 + 5968#64) 232 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗ F) ⊢ retPost []
      | .ok (st', pt) =>
        ∀ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
          paCur - (ops.tryFromPhys + hops.hrmPhys (input.length - 1)) ≤ pa' →
          saCur - (ops.tryFromSlots + hops.hrmSlots (input.length - 1)) ≤ sa' →
          (CliRunResultOwn pl m.Block sretPtr (some (st', pt)) ∗
            ptsTo inPtr dqIn input ∗
            CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
            openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗
            ptsToUninit (callPtr + 8#64) 32 ∗ ptsToUninit storesPtr 320 ∗
            ptsToUninit (ab 0) 40 ∗
            ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
            ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 32 ∗
            ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 672#64) 40 ∗
            ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
            ptsToUninit (ab 0 + 992#64) 240 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToUninit (ab 0 + 5968#64) 232 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗ F) ⊢ retPost []) :
    (CliAddressOwn m.Block (callPtr + 8#64) .full rName rDev ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsTo inPtr dqIn input ∗
      StoresOwn pl m.Block storesPtr .full st ∗
      CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
      openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap paCur saCur ∗
      (if (match input with
           | [] => false
           | tagB :: body =>
             if tagB = 2#8 then
               match ops.signalMsgTryFromEval body with
               | .error _ => false
               | .ok sm => (hops.decSignalEval tree.entries sm rName rDev lName lDev
                   st.identityOwn st.identityPeers st.sessions tape).isPanic
             else if tagB = 3#8 then
               match pksmParse body with
               | none => false
               | some pm => (hops.decPrekeyEval tree.entries pm rName rDev lName lDev
                   st.identityOwn st.identityPeers st.signed
                   st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape).isPanic
             else false)
        then abortEnv else emp) ∗
      ptsToUninit sretPtr 344 ∗
      ptsToUninit (ab 0) 40 ∗
      ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
      ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 32 ∗
      ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 672#64) 40 ∗
      ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
      ptsToUninit (ab 0 + 992#64) 240 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
      ptsToUninit (ab 0 + 5968#64) 232 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 62
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 callPtr, Val.int .w64 (ab 0 + 1232#64), Val.int .w64 (ab 0 + 5968#64),
         Val.int .w64 inPtr, Val.int .w64 (BitVec.ofNat 64 input.length), Val.int .w64 lPtr] := by
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl := cliAllLoadedCtx_to_storesDrop hctx
  dsimp only [runWpBlock]
  -- Split `remote` at `callPtr + 8` as two 128-bit chunks.
  refine Entails.trans (sepConj_mono_left _ (cliAddressOwn_split_w128 m.Block (callPtr + 8#64) rName rDev)) ?_
  refine sepExists_l fun rCap => sepExists_l fun rPtr => sepExists_l fun rPad7 =>
    pure_l fun ⟨_, hrLe, hr63, hrNe, hrBnd, hrPad7⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := ab 0 + 544#64) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := ab 0 + 608#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := (ab 0 + 608#64) + 8#64) (m := 8) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hRTail := (leBytes128_word128_exact (bs := leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7)
    (by simp [leBytes64, hrPad7])).symm
  have hLTail := (leBytes128_word128_exact (bs := leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7)
    (by simp [leBytes64, hpadMe7])).symm
  rw [hRTail, hLTail]
  -- B62: copies `remote` from `callPtr + 8..40` to `ab 0 + 544..576`, branches to B63 (`lCap + 1 != 0`).
  prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  dsimp only [ProofLib.V4.Val.encodeLE, wpOps]; prog_term
  have hlNotNeg1 : (BitVec.ofNat 64 lCap + 1#64 == 0#64) = false := by
    apply beq_false_of_ne; intro h; bv_omega
  simp only [hlNotNeg1, Bool.false_eq_true, ↓reduceIte]
  -- Forget `callPtr + 8..40` to `ptsToUninit (callPtr + 8#64) 32`!
  have hCallUninit : (ptsToU128 (callPtr + 8#64) .full (rPtr ++ BitVec.ofNat 64 rCap) ∗
      ptsTo (callPtr + 24#64) .full (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) 0))) ⊢
      |==> ptsToUninit (callPtr + 8#64) 32 := by
    dsimp only [ptsToU128]
    refine Entails.trans (sepConj_mono (bupd_forget_bytes (n := 16) _ _ (AtomSep.byteLen_leBytes128 _))
      (bupd_forget_bytes (n := 16) _ _ (AtomSep.byteLen_leBytes128 _)))
      (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    have hM := uninit_merge_2 (p := callPtr + 8#64) (m := 16) (n := 16) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM; exact hM
  have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost) 63 (by decide)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU128 (callPtr + 8#64) .full (rPtr ++ BitVec.ofNat 64 rCap) ∗
        ptsTo (callPtr + 24#64) .full (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) 0))) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hCallUninit) (bupd_elim_l ?_)
  -- B63: loads `ab 0 + 464` (`qTail`), writes `local` at `ab 0 + 608..640`, tests `input.length == 0`.
  prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  dsimp only [ProofLib.V4.Val.encodeLE, wpOps]; prog_term
  rw [← hRTail, ← hLTail]
  have hSplit544 : ptsTo (ab 0 + 544#64) .full (leBytes128 (rPtr ++ BitVec.ofNat 64 rCap)) =
      ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 552#64) .full rPtr := by
    rw [← ptsTo_pair64 (ab 0 + 544#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hSplit544]
  -- Shared error helper for `B130` (empty input or invalid wire tag byte).
  have hErrB130 :
      ((CliRunResultOwn pl m.Block sretPtr none ∗ ptsTo inPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap paCur saCur ∗
        ptsToUninit (callPtr + 8#64) 32 ∗ ptsToUninit storesPtr 320 ∗
        ptsToUninit (ab 0) 40 ∗
        ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
        ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 544#64) 32 ∗
        ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 672#64) 40 ∗
        ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
        ptsToUninit (ab 0 + 992#64) 240 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
        ptsToUninit (ab 0 + 5968#64) 232 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗ F) ⊢ retPost []) →
      (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗
        ptsTo (ab 0 + 560#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) ∗
        ptsTo rPtr .full rName ∗ VecU8Tail m.Block rCap rPtr .full rName ∗
        ptsToU64 (ab 0 + 608#64) .full (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (ab 0 + 616#64) .full lPtr ∗
        ptsTo (ab 0 + 624#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsTo inPtr dqIn input ∗ StoresOwn pl m.Block storesPtr .full st ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
        openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap paCur saCur ∗
        ptsToUninit sretPtr 344 ∗ ptsToUninit (callPtr + 8#64) 32 ∗
        ptsToUninit (ab 0) 40 ∗
        ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
        ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 672#64) 40 ∗
        ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
        ptsToUninit (ab 0 + 992#64) 240 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
        ptsToUninit (ab 0 + 5968#64) 232 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 130
          [Val.int .w64 storesPtr, Val.int .w64 sretPtr,
           Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 lPtr] := by
    intro hGoal
    have hFgt608 : (ptsToU64 (ab 0 + 608#64) .full (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (ab 0 + 616#64) .full lPtr ∗
        ptsTo (ab 0 + 624#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7)) ⊢
        |==> ptsToUninit (ab 0 + 608#64) 32 := by
      refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _)
        (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_bytes (n := 16) _ _ (by simp [leBytes64, hpadMe7])))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _))
        (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hM1 := uninit_merge_2 (p := ab 0 + 608#64) (m := 8) (n := 8) (by decide)
      have hM2 := uninit_merge_2 (p := ab 0 + 608#64) (m := 16) (n := 16) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM1 hM2
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 608#64) 8 ∗ ptsToUninit (ab 0 + 616#64) 8) ∗
          ptsToUninit (ab 0 + 624#64) 16) ?_
      exact Entails.trans (sepConj_mono_left _ hM1) hM2
    have hFgt560 : ptsTo (ab 0 + 560#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) ⊢
        |==> ptsToUninit (ab 0 + 560#64) 16 :=
      bupd_forget_bytes (n := 16) _ _ (by simp [leBytes64, hrPad7])
    have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost) 130 (by decide)
    dsimp only [runWpBlock]
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU64 (ab 0 + 608#64) .full (BitVec.ofNat 64 lCap) ∗
            ptsToU64 (ab 0 + 616#64) .full lPtr ∗
            ptsTo (ab 0 + 624#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7)) ∗
          ptsTo (ab 0 + 560#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) ∗
          (ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName)) ∗
        (ptsTo rPtr .full rName ∗ VecU8Tail m.Block rCap rPtr .full rName) ∗ _) ?_
    refine Entails.trans (sepConj_mono
      (sepConj_mono hFgt608 (sepConj_mono hFgt560 (bupd_vecTail_to_raw m.Block lCap lPtr lName hlLe hlNe)))
      (sepConj_mono_left _ (bupd_vecTail_to_raw m.Block rCap rPtr rName hrLe hrNe))) ?_
    refine bupd_elim_3 ?_
    refine Entails.trans (by sep_perm : _ ⊢ |==> RawHeapBuf m.Block rCap rPtr ∗ _) (bupd_elim_l ?_)
    refine Entails.trans (by sep_perm)
      (run_b130_ok m storesPtr sretPtr lPtr rPtr lCap rCap paCur saCur st
        (ptsTo inPtr dqIn input ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
          openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗
          ptsToUninit (callPtr + 8#64) 32 ∗ ptsToUninit (ab 0) 40 ∗
          ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
          ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 560#64) 16 ∗
          ptsToUninit (ab 0 + 608#64) 32 ∗ ptsToUninit (ab 0 + 672#64) 40 ∗
          ptsToUninit (ab 0 + 800#64) 48 ∗ ptsToUninit (ab 0 + 896#64) 16 ∗
          ptsToUninit (ab 0 + 992#64) 240 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
          ptsToUninit (ab 0 + 5968#64) 232 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗ F)
        hpl_d hctx_d hrt hm (by omega) hsret hl63 hr63 ?_)
    have hFgt544 : (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 552#64) .full rPtr ∗ ptsToUninit (ab 0 + 560#64) 16) ⊢
        |==> ptsToUninit (ab 0 + 544#64) 32 := by
      refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _) (sepConj_mono_left _ (bupd_forget_u64 _ _))) ?_
      refine bupd_elim_l (Entails.trans (by sep_perm : _ ⊢ |==> ptsToUninit (ab 0 + 552#64) 8 ∗ _)
        (bupd_elim_l (Entails.trans ?_ (bupd_intro _))))
      have hM1 := uninit_merge_2 (p := ab 0 + 544#64) (m := 8) (n := 8) (by decide)
      have hM2 := uninit_merge_2 (p := ab 0 + 544#64) (m := 16) (n := 16) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM1 hM2
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 544#64) 8 ∗ ptsToUninit (ab 0 + 552#64) 8) ∗
          ptsToUninit (ab 0 + 560#64) 16) ?_
      exact Entails.trans (sepConj_mono_left _ hM1) hM2
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 544#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 552#64) .full rPtr ∗ ptsToUninit (ab 0 + 560#64) 16) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hFgt544) (bupd_elim_l ?_)
    exact Entails.trans (by sep_perm) hGoal
  -- Now case split on `input` (`[]` vs `tagB :: body`)!
  cases input with
  | nil =>
    dsimp only [List.length_nil] at hRet hErrB130 ⊢
    simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide,
      Bool.false_eq_true, ↓reduceIte, AtomSep.emp_sepConj]
    exact Entails.trans (by sep_perm) (hErrB130 (hRet paCur saCur nextPtr tape (Nat.sub_le _ _) (Nat.sub_le _ _)))
  | cons tagB body =>
    simp only [List.length_cons] at hin_bnd hin_le hPhys hSlots hRet ⊢
    have hSub1 : body.length + 1 - 1 = body.length := Nat.add_sub_cancel _ 1
    rw [hSub1] at hPhys hSlots hRet
    have hLenNe0 : (BitVec.ofNat 64 (body.length + 1) == 0#64) = false := by
      apply beq_false_of_ne; intro h; bv_omega
    simp only [hLenNe0, Bool.false_eq_true, ↓reduceIte]
    -- B64: split `ptsTo inPtr dqIn (tagB :: body)` and load `tagB`!
    have hCons := ptsTo_cons_byte inPtr dqIn tagB body (by omega)
    rw [hCons]
    prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    by_cases hTag3 : tagB = 3#8
    · subst hTag3
      have h3ne2 : (3#8 : BitVec 8) ≠ 2#8 := by decide
      simp only [h3ne2, ↓reduceIte] at hDom hPanicFs hRet ⊢
      rw [show (((BitVec.zeroExtend 64 3#8).truncate 32 - 3#32) == 0#32) = true by decide]
      simp only [↓reduceIte]
      refine Entails.trans (by sep_perm)
        (run_b77_pksm_ok m ops hops hPksmTry hDecPk
          storesPtr sretPtr inPtr nextPtr lPtr rPtr lCap rCap paCur saCur padMe7 rPad7
          dqIn dqFs dqTape tree rName rDev lName lDev st body tape
          (ptsToU8 inPtr dqIn 3#8 ∗ ptsToUninit (callPtr + 8#64) 32 ∗
            ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
            ptsToUninit (ab 0 + 9136#64) 48 ∗ F)
          hpl hctx hrt hm hAb hsret hstores_nz hstores_al hstores hin_bnd (by omega)
          hlLe hl63 hlNe hlBnd hpadMe7 hrLe hr63 hrNe hrBnd hrPad7 hStack
          hDom.1 hDom.2 hPanicFs hPhys hSlots ?_)
      cases hPk : pksmParse body with
      | none =>
        rw [hPk] at hRet; dsimp only at hRet ⊢
        intro pa' sa' hPa' hSa'
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU8 inPtr dqIn 3#8 ∗ ptsTo (inPtr + 1#64) dqIn body) ∗ _) ?_
        rw [← hCons]
        exact Entails.trans (by sep_perm) (hRet pa' sa' nextPtr tape hPa' hSa')
      | some pm =>
        rw [hPk] at hRet; dsimp only at hRet ⊢
        cases hEv : hops.decPrekeyEval tree.entries pm rName rDev lName lDev
            st.identityOwn st.identityPeers st.signed st.kyberOneTime st.kyberLastResort
            st.oneTime st.sessions tape with
        | panic => exact trivial
        | err =>
          rw [hEv] at hRet; dsimp only at hRet ⊢
          intro pa' sa' np' tp' hPa' hSa'
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToU8 inPtr dqIn 3#8 ∗ ptsTo (inPtr + 1#64) dqIn body) ∗ _) ?_
          rw [← hCons]
          exact Entails.trans (by sep_perm) (hRet pa' sa' np' tp' hPa' hSa')
        | ok res =>
          rcases res with ⟨pt, c1, c2, c4, c5, c6, c7⟩
          rw [hEv] at hRet; dsimp only at hRet ⊢
          intro pa' sa' np' tp' hPa' hSa'
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToU8 inPtr dqIn 3#8 ∗ ptsTo (inPtr + 1#64) dqIn body) ∗ _) ?_
          rw [← hCons]
          exact Entails.trans (by sep_perm) (hRet pa' sa' np' tp' hPa' hSa')
    · have hNot3 : (((BitVec.zeroExtend 64 tagB).truncate 32 - 3#32) == 0#32) = false := by
        apply beq_false_of_ne; intro h; apply hTag3; bv_omega
      simp only [hNot3, Bool.false_eq_true, ↓reduceIte]
      -- B65: tests `tagB == 2#8`!
      prog_enter; v5_ipm_do (repeat prog_pure)
      dsimp only [wpOps]; prog_term
      by_cases hTag2 : tagB = 2#8
      · subst hTag2
        simp only [↓reduceIte] at hDom hPanicFs hRet ⊢
        rw [show (!(((BitVec.zeroExtend 64 2#8).truncate 32 - 2#32) == 0#32)) = false by decide]
        simp only [Bool.false_eq_true, ↓reduceIte]
        -- Split `ab 0 + 992..1232` (240 B) into `992..1120` (128 B) + `1120..1232` (112 B) for `run_b66_sm_ok`!
        rw [ptsToUninit_add (addr := ab 0 + 992#64) (m := 128) (n := 112) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine Entails.trans (by sep_perm)
          (run_b66_sm_ok m ops hops hSmTry hDecSig
            storesPtr sretPtr inPtr nextPtr lPtr rPtr lCap rCap paCur saCur padMe7 rPad7
            dqIn dqFs dqTape tree rName rDev lName lDev st body tape
            (ptsToU8 inPtr dqIn 2#8 ∗ ptsToUninit (callPtr + 8#64) 32 ∗
              ptsToUninit (ab 0) 40 ∗
              ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
              ptsToUninit (ab 0 + 672#64) 40 ∗ ptsToUninit (ab 0 + 992#64) 128 ∗
              ptsToUninit (ab 0 + 5968#64) 232 ∗ F)
            hpl hctx hrt hm hAb hsret hstores_nz hstores_al hstores hin_bnd (by omega)
            hlLe hl63 hlNe hlBnd hpadMe7 hrLe hr63 hrNe hrBnd hrPad7 hStack
            hDom.1 hDom.2 hPanicFs hPhys hSlots ?_)
        have hM992 : (ptsToUninit (ab 0 + 992#64) 128 ∗ ptsToUninit (ab 0 + 1120#64) 112) ⊢
            ptsToUninit (ab 0 + 992#64) 240 := by
          have h := uninit_merge_2 (p := ab 0 + 992#64) (m := 128) (n := 112) (by decide)
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
        cases hSm : ops.signalMsgTryFromEval body with
        | error err =>
          rw [hSm] at hRet; dsimp only at hRet ⊢
          intro pa' sa' hPa' hSa'
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToU8 inPtr dqIn 2#8 ∗ ptsTo (inPtr + 1#64) dqIn body) ∗
              (ptsToUninit (ab 0 + 992#64) 128 ∗ ptsToUninit (ab 0 + 1120#64) 112) ∗ _) ?_
          rw [← hCons]
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hM992)) ?_
          exact Entails.trans (by sep_perm) (hRet pa' sa' nextPtr tape hPa' hSa')
        | ok sm =>
          rw [hSm] at hRet; dsimp only at hRet ⊢
          cases hEv : hops.decSignalEval tree.entries sm rName rDev lName lDev
              st.identityOwn st.identityPeers st.sessions tape with
          | panic => exact trivial
          | err =>
            rw [hEv] at hRet; dsimp only at hRet ⊢
            intro pa' sa' np' tp' hPa' hSa'
            refine Entails.trans (by sep_perm :
              _ ⊢ (ptsToU8 inPtr dqIn 2#8 ∗ ptsTo (inPtr + 1#64) dqIn body) ∗
                (ptsToUninit (ab 0 + 992#64) 128 ∗ ptsToUninit (ab 0 + 1120#64) 112) ∗ _) ?_
            rw [← hCons]
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hM992)) ?_
            exact Entails.trans (by sep_perm) (hRet pa' sa' np' tp' hPa' hSa')
          | ok res =>
            rcases res with ⟨pt, c1, c2, c3⟩
            rw [hEv] at hRet; dsimp only at hRet ⊢
            intro pa' sa' np' tp' hPa' hSa'
            refine Entails.trans (by sep_perm :
              _ ⊢ (ptsToU8 inPtr dqIn 2#8 ∗ ptsTo (inPtr + 1#64) dqIn body) ∗
                (ptsToUninit (ab 0 + 992#64) 128 ∗ ptsToUninit (ab 0 + 1120#64) 112) ∗ _) ?_
            rw [← hCons]
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hM992)) ?_
            exact Entails.trans (by sep_perm) (hRet pa' sa' np' tp' hPa' hSa')
      · have hNot2 : (!(((BitVec.zeroExtend 64 tagB).truncate 32 - 2#32) == 0#32)) = true := by
          have h : (((BitVec.zeroExtend 64 tagB).truncate 32 - 2#32) == 0#32) = false := by
            apply beq_false_of_ne; intro h; apply hTag2; bv_omega
          rw [h]; rfl
        simp only [hNot2, hTag2, hTag3, Bool.false_eq_true, ↓reduceIte, AtomSep.emp_sepConj] at hRet ⊢
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU8 inPtr dqIn tagB ∗ ptsTo (inPtr + 1#64) dqIn body) ∗ _) ?_
        rw [← hCons]
        exact Entails.trans (by sep_perm) (hErrB130 (hRet paCur saCur nextPtr tape (Nat.sub_le _ _) (Nat.sub_le _ _)))

end

end LibsignalBinary.Proofs.Cli.MainRunRecv
