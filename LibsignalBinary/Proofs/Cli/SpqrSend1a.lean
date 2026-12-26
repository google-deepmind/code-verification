/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust
import GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp
import LibsignalBinary.Proofs.Crypto.Spec
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates
import LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers
import LibsignalBinary.Proofs.Cli.SpqrSendPrologueBase
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendPanic

/-!
# `spqr::send::<Coins>` Panic Deps & `SampleNTT` Divergence (`Cli.SpqrSend1a`)

Defines `chainSendKeyPanicSpec`, `chainKeyNextChainKeyPanicSpec`, `CliSpqrSendPanicExtDeps`,
and proves `spqr_send_coins_stuck` via ProofLib V5 (`GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp`)
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSend1a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk AbiFlavor SepProp SepPersistent Dfrac Entails MachineRegs StackBelow ExecAt
  emp regsOwn ptsTo ptsToU64 ptsToUninit Reaches pers_dup
  sepConj_emp emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  sepForall_intro sepImp_intro
  pure_sepConj_elim_left pure_sepConj_elim_right pure_sepConj_intro_left
  bupd_intro ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
)
open AtomSep.ABI.V2 (
  CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_relocs
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded TargetRef)
open ProofLib.V4 (
  AllocaId BlockId CallConv CallConvId Op SymId Val V4Fn V4CallSpec wpFnTerm wpBlockTerm
  uninitBupd uninitBupd_intro
)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64AtomCalleeDesc Arm64DataRefDesc Arm64AtomSymDesc
  FrameChunksAbLayout allocaRes arm64V4Arch callConvToCallSig? readCallConvArgs
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (mkV4SretSpec aapcs64GprVals)
open VerifiedLibraries.Mallocng (CALLOC_ALLZEROP_ZERO_MAX MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (callocNonOomSpec rustNoAllocShimSpec rdlAllocZeroedSpec)
open CryptoGames.MLKEM (Mlkem768FromSeedTerminates Mlkem768Encaps1Terminates)
open CryptoGames.LibsignalSession (ShaCompress ChainKey)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem ChainPanic Epoch EpochSecret Chain V1State PqRatchetState States
  spqrPolyApi spqrAuthApi spqrDecodeState spqrHkdfWith
)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Spec (mlkemFromSeedSym mlkemEncaps1Sym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own ChainKeyAt)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDraw coinsDraw_fst_length coinsFillSpec coins_fill_sym_ok
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (SampleNttStuckPost sampleNttStuckPost_absorb)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  spqrSendCoinsAtom spqrSendCoinsJtAtom spqrChainSendKeySym chainKeyNextChainKeySym
  CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn AuthenticatorOwn ChainOwn OptVersionNegotiationPBOwn OptChainPBOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  nicheMinus2Word nicheMinus3Word UnchunkedKeysUnsampledOwn UnchunkedHeaderReceivedOwn
  V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn PqRatchetStateResultOwn
  StatesOwn StatesResultOwn SpqrSendSampleNttTerminates
)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (relocatable_ptsTo)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (
  statesTagWord StatesBodyOwn relocatable_statesBodyOwn statesOwn_iff_tag_and_body
  relocatable_optPqRatchetInnerPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  coinsTapePad spqrDecodeStateSpec statesFromPbSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets CliSpqrSendExtDeps SignalMessageBuilder MkgGenerator
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (topStateTight_v1Pb_exists_tight)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (CliSpqrSendArmsExtraDeps)
open LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers (
  ctx_send_code leBytes128_word128_exact AuthHdrChunks AuthHeapOwn authenticatorOwn_to_chunks
)
open LibsignalBinary.Proofs.Cli.SpqrSendPrologueBase (
  ctx_send_jt OptVnRest optVnOwn_to_split v1StatePBOwn_peek_head
)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (
  headerReceivedStuckPhys headerReceivedStuckSlots
)
open LibsignalBinary.Proofs.Cli.SpqrSendPanic (spqrSend_not_terminates_cases)
open GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp (
  cliSpqrSendCoins_cc cliSpqrSendCoins_ccTable cliSpqrSendCoins_hints
  cliSpqrSendCoins_l2 cliSpqrSendCoins_lowerSoundWith
)

attribute [local irreducible] CliSpqrSendLoadedCtx Mlkem768FromSeedTerminates Mlkem768Encaps1Terminates
  spqrHkdfWith RustVecU8Own CoinsState OptChainPBOwn
set_option maxRecDepth 100000

/-! ## 1. External Panic Callee `AbiSpec`s & `CliSpqrSendPanicExtDeps` -/

@[expose] def chainSendKeyPanicSpec (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr sretPtr : BitVec 64) (ch : Chain) (ep : Epoch)
    (cp : ChainPanic) (abortPre : SepProp) (pa sa pn sln sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = ep ∧ rb.x8 = sretPtr ∧ Chain.sendKey (spqrHkdfWith F) ch ep = .error (.panic cp) ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x28 ≤ 2 ^ 64 ∧ pn ≤ pa ∧ sln ≤ sa⌝ ∗
    ptsToUninit sretPtr 0x28 ∗ ChainOwn block selfPtr .full ch ∗ heap pa sa ∗ abortPre
  post := fun _ _ => ⌜False⌝

#derive_abi_frames chainSendKeyPanicSpec

@[expose] def chainKeyNextChainKeyPanicSpec (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (abortPre : SepProp) (pa sa sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb =>
    ⌜rb.x0 = ckPtr ∧ rb.x8 = sretPtr ∧ ck.index = BitVec.allOnes 32 ∧ sretPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 36 ∗ ChainKeyAt ckPtr dqCk ck ∗ heap pa sa ∗ abortPre
  post := fun _ _ => ⌜False⌝

#derive_abi_frames chainKeyNextChainKeyPanicSpec

/-- Reachable external `Spqr`, `Protocol`, and `Mallocng` contracts complementing `CliSpqrSendExtDeps`
for `spqr::send::<Coins>` and `<OutgoingTripleRatchet>::encrypt::<Coins>`. -/
structure CliSpqrSendPanicExtDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (B : CliSpqrSendBudgets) (callocStack _hookStack : Nat) (abortPre : SepProp)
    (allowOtr : Prop := True) (allowMlKem : Prop := True) : Prop where
  arms_extra : CliSpqrSendArmsExtraDeps onExit pl ctx m B allowMlKem
  calloc_ok : ∀ pa sa, AbiCallOk onExit (pl.symAddr "calloc") ctx (callocNonOomSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa callocStack)
  chain_send_key_panic : ∀ (selfPtr sretPtr : BitVec 64) (ch : Chain) (ep : Epoch) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrChainSendKeySym) ctx
      (chainSendKeyPanicSpec F m.Heap m.Block selfPtr sretPtr ch ep .ctrOverflow abortPre pa sa B.chainSendKeyPhys B.chainSendKeySlots B.chainSendKeyStack)
  ck_next_chain_key_panic : allowOtr →
    ∀ (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx (chainKeyNextChainKeyPanicSpec m.Heap ckPtr sretPtr dqCk ck abortPre pa sa B.ckNextChainKeyStack)

/-! ## 2. ProofLib V5 `SampleNTT` Divergence Propagation (`spqr_send_coins_stuck`) -/

private def StuckCont (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) : SepProp :=
  ∀ₛ pc', SampleNttStuckPost pl pc' -∗ ExecAt onExit pc'

private theorem reaches_to_any_post_with_cont {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {P : SepProp} (Q : BitVec 64 → SepProp)
    (h : Reaches onExit pc P (SampleNttStuckPost pl)) :
    Reaches onExit pc (P ∗ StuckCont onExit pl) Q := by
  rw [Reaches.iff_execAt]
  let KQ : SepProp := ∀ₛ pc', Q pc' -∗ ExecAt onExit pc'
  have h1 : Reaches onExit pc (P ∗ KQ) (SampleNttStuckPost pl) :=
    Reaches.mono_post (fun pc' => sampleNttStuckPost_absorb pl pc' KQ) (Reaches.frame KQ h)
  rw [Reaches.iff_execAt] at h1
  unfold StuckCont
  exact Entails.trans (by sep_perm) h1

private theorem reaches_of_false_with_cont {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {P : SepProp}
    (h : Reaches onExit pc (P ∗ StuckCont onExit pl) (fun _ => ⌜False⌝)) :
    Reaches onExit pc P (SampleNttStuckPost pl) := by
  rw [Reaches.iff_execAt] at h ⊢
  have hemp : emp ⊢ (∀ₛ pc', ⌜False⌝ -∗ ExecAt onExit pc') :=
    sepForall_intro fun _ => sepImp_intro
      (Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (pure_sepConj_elim_left False.elim))
  unfold StuckCont at h
  exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (Entails.trans (sepConj_mono Entails.rfl hemp) h)

private def listAt (xs : List (BitVec 64)) (i : Nat) : BitVec 64 :=
  match xs, i with
  | [], _ => 0#64
  | a :: _, 0 => a
  | _ :: t, n + 1 => listAt t n

private def regsOfGpr (xs : List (BitVec 64)) (x8 : BitVec 64 := 0#64) : MachineRegs :=
  { x0 := listAt xs 0, x1 := listAt xs 1, x2 := listAt xs 2,
    x3 := listAt xs 3, x4 := listAt xs 4, x5 := listAt xs 5,
    x6 := listAt xs 6, x8 := x8 }

private def stuckSymAddr (pl : LinkPlacement) (sym : SymId) : BitVec 64 :=
  match cliSpqrSendCoins_hints.callees.find? (fun d => d.sym == sym) with
  | some d => pl.resolveTarget d.target d.addend
  | none =>
    match cliSpqrSendCoins_hints.dataRefs.find? (fun d => d.sym == sym) with
    | some d => pl.resolveTarget d.target d.addend - BitVec.ofInt 64 d.symAddend
    | none =>
      match cliSpqrSendCoins_hints.syms.find? (fun d => d.sym == sym) with
      | some d => pl.resolveTarget d.target d.addend
      | none => 0#64

private theorem stuckSymAddr_dataRefs (pl : LinkPlacement) :
    ∀ desc ∈ cliSpqrSendCoins_hints.dataRefs,
      stuckSymAddr pl desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
  intro desc hd
  have hcheck : cliSpqrSendCoins_hints.dataRefs.all (fun d =>
      (cliSpqrSendCoins_hints.callees.find? (fun c => c.sym == d.sym)).isNone &&
      match cliSpqrSendCoins_hints.dataRefs.find? (fun r => r.sym == d.sym) with
      | some r => r.target == d.target &&
          (BitVec.ofInt 64 r.addend - BitVec.ofInt 64 r.symAddend ==
            BitVec.ofInt 64 d.addend - BitVec.ofInt 64 d.symAddend)
      | none => false) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hcheck desc hd
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h1
  rcases h1 with ⟨hc, hmatch⟩
  cases hr : cliSpqrSendCoins_hints.dataRefs.find? (fun r => r.sym == desc.sym) with
  | none => rw [hr] at hmatch; simp at hmatch
  | some r =>
    rw [hr] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨htgt, hoff⟩
    simp only [stuckSymAddr, hc, hr, htgt]
    cases desc.target <;> simp only [LinkPlacement.resolveTarget] <;> bv_omega

private theorem stuckSymAddr_syms (pl : LinkPlacement) :
    ∀ desc ∈ cliSpqrSendCoins_hints.syms,
      stuckSymAddr pl desc.sym = pl.resolveTarget desc.target desc.addend := by
  intro desc hs
  have hcheck : cliSpqrSendCoins_hints.syms.all (fun d =>
      (cliSpqrSendCoins_hints.callees.find? (fun c => c.sym == d.sym)).isNone &&
      match cliSpqrSendCoins_hints.dataRefs.find? (fun r => r.sym == d.sym) with
      | some r => r.target == d.target &&
          (BitVec.ofInt 64 r.addend - BitVec.ofInt 64 r.symAddend == BitVec.ofInt 64 d.addend)
      | none => cliSpqrSendCoins_hints.syms.find? (fun s => s.sym == d.sym) == some d) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hcheck desc hs
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h1
  rcases h1 with ⟨hc, hmatch⟩
  cases hr : cliSpqrSendCoins_hints.dataRefs.find? (fun r => r.sym == desc.sym) with
  | some r =>
    rw [hr] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨htgt, hoff⟩
    simp only [stuckSymAddr, hc, hr, htgt]
    cases desc.target <;> simp only [LinkPlacement.resolveTarget] <;> bv_omega
  | none =>
    rw [hr] at hmatch
    simp only [beq_iff_eq] at hmatch
    simp only [stuckSymAddr, hc, hr, hmatch]

private theorem ptsTo_discarded_subslice (addr : BitVec 64) (bs : List (BitVec 8))
    (off len : Nat) (hlen : off + len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ptsTo addr .discarded bs ⊢
      ptsTo (addr + BitVec.ofNat 64 off) .discarded ((bs.drop off).take len) := by
  have h1 := AtomSep.ptsTo_append (addr := addr) (dq := .discarded)
    (bs1 := bs.take off) (bs2 := bs.drop off) (by simp; omega)
  rw [List.take_append_drop, show (bs.take off).length = off by simp; omega] at h1
  have h2 := AtomSep.ptsTo_append (addr := addr + BitVec.ofNat 64 off) (dq := .discarded)
    (bs1 := (bs.drop off).take len) (bs2 := (bs.drop off).drop len) (by simp; omega)
  rw [List.take_append_drop] at h2
  rw [h1, h2]
  exact Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_left _ _)

private theorem stuckSymAddr_4 (pl : LinkPlacement) :
    stuckSymAddr pl 4 = pl.atomAddr spqrSendCoinsJtAtom.id := by
  have h := stuckSymAddr_syms pl ⟨4, .atom spqrSendCoinsJtAtom.id 0, 0⟩ (by decide +kernel)
  simpa [LinkPlacement.resolveTarget] using h

private theorem stuckSymAddr_5 (pl : LinkPlacement) :
    stuckSymAddr pl 5 = pl.atomAddr spqrSendCoinsAtom.id := by
  have h := stuckSymAddr_dataRefs pl ⟨5, .atom spqrSendCoinsAtom.id 0, 0, 0⟩ (by decide +kernel)
  simpa [LinkPlacement.resolveTarget] using h

private def mkV4AbiVoid (ccId nArgs : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs 0 (fun xs => abi.pre (regsOfGpr xs)) (fun xs _ => abi.post (regsOfGpr xs) {})

private def mkV4Abi1 (ccId nArgs : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs 1 (fun xs => abi.pre (regsOfGpr xs)) (fun xs rs => abi.post (regsOfGpr xs) { x0 := rs.getD 0 0#64 })

private def mkV4AbiSret (ccId nArgs : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4SretSpec ccId nArgs (fun x8 xs => abi.pre (regsOfGpr xs x8)) (fun x8 xs => abi.post (regsOfGpr xs x8) {})

private def mlkemFromSeedStuckAbi (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac) (seed : List.Vector (BitVec 8) 64) (sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb =>
    ⌜rb.x0 = seedPtr ∧ rb.x8 = sretPtr ∧ ¬ Mlkem768FromSeedTerminates seed ∧
      seedPtr.toNat + 64 ≤ 2 ^ 64 ∧ sretPtr.toNat + 2400 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList ∗ StuckCont onExit pl
  post := fun _ _ => ⌜False⌝

private def mlkemEncaps1StuckAbi (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb =>
    ⌜rb.x0 = hdrPtr ∧ rb.x1 = BitVec.ofNat 64 hdr.length ∧ rb.x2 = randPtr ∧
      rb.x3 = esPtr ∧ rb.x4 = 2080#64 ∧ rb.x5 = ssPtr ∧ rb.x6 = 32#64 ∧ rb.x8 = sretPtr ∧
      ¬ Mlkem768Encaps1Terminates hdr ∧ hdr.length < 2 ^ 64 ∧
      hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧ randPtr.toNat + 32 ≤ 2 ^ 64 ∧
      esPtr.toNat + 2080 ≤ 2 ^ 64 ∧ ssPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 961 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗
    ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList ∗ StuckCont onExit pl
  post := fun _ _ => ⌜False⌝

private def bupdAbi (abi : AbiSpec) : AbiSpec :=
  { abi with pre := fun rb => |==> abi.pre rb }

private def stuckEnvCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (callocStack : Nat) : Arm64EnvCtx where
  symAddr := stuckSymAddr pl
  calls := fun sym cc s =>
    match sym, cc with
    | 0, 1 => ∃ vh sr dq bs pa sa, bs.length ≤ 300000 ∧ TopStateTight F K bs ∧
        s = mkV4AbiSret 1 1 (spqrDecodeStateSpec m.Heap m.Block vh sr dq bs pa sa
          (B.decodeStatePhys bs.length) (B.decodeStateSlots bs.length) B.decodeStateStack)
    | 1, 2 => ∃ dq bs, s = mkV4Abi1 2 3 (memcpyUninitSpec dq bs)
    | 3, 1 => ∃ pp sr pb pa sa, (∃ st0, BOkTight (F := F) st0 ∧ pb = st0.into_pb) ∧
        s = mkV4AbiSret 1 1 (bupdAbi (statesFromPbSpec F m.Heap m.Block pp sr pb pa sa
          B.statesFromPbPhys B.statesFromPbSlots B.statesFromPbStack))
    | 6, 3 => ∃ dq dst np old tape, s = mkV4Abi1 3 2 (coinsFillSpec pl dq dst np old tape)
    | 7, 1 => ∃ sp sr dq seed, s = mkV4AbiSret 1 1 (bupdAbi (mlkemFromSeedStuckAbi onExit pl sp sr dq seed B.mlkemFromSeedStack))
    | 9, 5 => s = mkV4AbiVoid 5 0 rustNoAllocShimSpec
    | 19, 3 => ∃ pa sa, s = mkV4Abi1 3 2 (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa (Nat.max 48 callocStack))
    | 20, 8 => ∃ hp rp esp ssp sr dqh dqr hdr rand,
        s = mkV4AbiSret 8 7 (bupdAbi (mlkemEncaps1StuckAbi onExit pl hp rp esp ssp sr dqh dqr hdr rand B.mlkemEncaps1Stack))
    | _, _ => False
  callsInd := fun _ _ _ => False

private theorem callee_target_eq (sym : SymId) (tgt : TargetRef)
    (hcheck : cliSpqrSendCoins_hints.callees.all (fun d =>
      if d.sym == sym then decide (d.target = tgt ∧ d.addend = 0) else true) = true)
    {desc : Arm64AtomCalleeDesc} (hd : desc ∈ cliSpqrSendCoins_hints.callees) (hs : desc.sym = sym) :
    desc.target = tgt ∧ desc.addend = 0 := by
  have h1 := List.all_eq_true.mp hcheck desc hd
  simp only [hs, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
  exact h1

private theorem stuck_lowerSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (callocStack hookStack calleeStack : Nat) (abortPre : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem)
    (hmlkem : allowMlKem)
    (hsn1 : B.decodeStateStack ≤ calleeStack) (hsn2 : B.statesFromPbStack ≤ calleeStack)
    (hsn3 : 80 ≤ calleeStack) (hsn4 : Nat.max 48 callocStack ≤ calleeStack)
    (hsn_fs : B.mlkemFromSeedStack ≤ calleeStack) (hsn_ec : B.mlkemEncaps1Stack ≤ calleeStack) :
    ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr spqrSendCoinsAtom.id) ctx (stuckEnvCtx pl m F K B callocStack)
      cliSpqrSendCoins_cc (0x1f80 + calleeStack) .sysv
      (FrameChunksAbLayout cliSpqrSendCoins_hints.frameSize cliSpqrSendCoins_hints.chunks)
      cliSpqrSendCoins_l2 := by
  have hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl := ctx_send_code hctx
  have hven : ctx ⊢ AtomVeneersLoaded spqrSendCoinsAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (atomVeneersLoaded_of_relocs (fun r _ _ => hpl.no_veneers spqrSendCoinsAtom.id r.offset))
  have hcoins_ctx : ctx ⊢ CoinsCodeCtx pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hjt_ctx : ctx ⊢ ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes :=
    Entails.trans (ctx_send_jt hctx)
      (AtomSep.ObjLink.roDataAtomLoaded_noRelocs (atom := spqrSendCoinsJtAtom) (pl := pl) rfl rfl)
  have hjt_ext : ∀ d ∈ cliSpqrSendCoins_hints.jumpTablesExt,
      ctx ⊢ ptsTo ((stuckEnvCtx pl m F K B callocStack).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend)
        .discarded (List.flatMap leBytes16 d.entries) := by
    intro d hd
    have hmem : d ∈ cliSpqrSendCoins_hints.jumpTablesExt := hd
    simp only [cliSpqrSendCoins_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · have hsub := ptsTo_discarded_subslice (pl.atomAddr spqrSendCoinsJtAtom.id)
        spqrSendCoinsJtAtom.bytes 44 20 (by decide) (by decide)
      have heq : (spqrSendCoinsJtAtom.bytes.drop 44).take 20 =
          List.flatMap leBytes16 [0xbb#16, 0x0#16, 0x7b#16, 0x0#16, 0x3c#16, 0xc8#16, 0xe7#16, 0xa4#16, 0x125#16, 0x66#16] := by
        decide +kernel
      rw [heq] at hsub
      dsimp only [stuckEnvCtx]; rw [stuckSymAddr_4 pl]
      exact Entails.trans hjt_ctx hsub
    · have hsub := ptsTo_discarded_subslice (pl.atomAddr spqrSendCoinsJtAtom.id)
        spqrSendCoinsJtAtom.bytes 22 22 (by decide) (by decide)
      have heq : (spqrSendCoinsJtAtom.bytes.drop 22).take 22 =
          List.flatMap leBytes16 [0x0#16, 0x1ef#16, 0x156#16, 0x1b3#16, 0x120#16, 0x20b#16, 0x21b#16, 0x1ce#16, 0x246#16, 0x13b#16, 0x236#16] := by
        decide +kernel
      rw [heq] at hsub
      dsimp only [stuckEnvCtx]; rw [stuckSymAddr_4 pl]
      exact Entails.trans hjt_ctx hsub
  refine cliSpqrSendCoins_lowerSoundWith onExit pl ctx (stuckEnvCtx pl m F K B callocStack)
    calleeStack (fun _ => calleeStack) hcode hven (fun _ _ => Nat.le_refl _) ?_
    (stuckSymAddr_syms pl) (stuckSymAddr_dataRefs pl) hjt_ext
  intro desc calleeCc sig spec hd hLk hSig hCall
  have hWeak : pl.isUndefWeakTarget desc.target = false := by
    have hall : cliSpqrSendCoins_hints.callees.all (fun d =>
      match d.target with | .sym _ w => !w | .atom _ _ => true) = true := by decide +kernel
    have h1 := List.all_eq_true.mp hall desc hd
    cases ht : desc.target with
    | atom id off => simp [LinkPlacement.isUndefWeakTarget]
    | sym name w =>
      simp only [ht, Bool.not_eq_true'] at h1
      subst h1; simp [LinkPlacement.isUndefWeakTarget]
  have hFlav : desc.flavor = .sysv := by
    have hall : cliSpqrSendCoins_hints.callees.all (fun d => d.flavor == .sysv) = true := by decide +kernel
    have h1 := List.all_eq_true.mp hall desc hd
    cases hf : desc.flavor with
    | sysv => rfl
    | fixedX18 => rw [hf] at h1; exact absurd h1 (by decide)
    | goInternal => rw [hf] at h1; exact absurd h1 (by decide)
  rw [hFlav] at hSig
  refine ⟨hWeak, ?_⟩
  rcases desc with ⟨dsym, dtarget, daddend, dccId, dstack, dflav, dpres⟩
  dsimp only [stuckEnvCtx] at hCall
  split at hCall
  · -- sym=0, cc=1: decode_state
    obtain ⟨htgt, hadd⟩ := callee_target_eq 0 (.sym "_RNvCs9vWyNfiRYgx_4spqr12decode_state" false) (by decide +kernel) hd rfl
    dsimp only at htgt hadd ⊢; rw [htgt, hadd, LinkPlacement.resolveTarget_sym_zero]
    rcases hCall with ⟨vh, sr, dq, bs, pa, sa, hlen, htight, rfl⟩
    simp only [cliSpqrSendCoins_ccTable] at hLk
    cases hLk; simp only [callConvToCallSig?] at hSig; cases hSig
    exact FnSpecAt.ofAbiCallOk_sret (abiSpec := spqrDecodeStateSpec m.Heap m.Block vh sr dq bs pa sa
        (B.decodeStatePhys bs.length) (B.decodeStateSlots bs.length) B.decodeStateStack) hsn1
      (fun _ => by dsimp [regsOfGpr, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => by dsimp [regsOfGpr, aapcs64GprVals]; exact Entails.rfl)
      (deps.decode_state_ok vh sr dq bs pa sa hlen htight)
  · -- sym=1, cc=2: memcpy
    obtain ⟨htgt, hadd⟩ := callee_target_eq 1 (.sym "memcpy" false) (by decide +kernel) hd rfl
    dsimp only at htgt hadd ⊢; rw [htgt, hadd, LinkPlacement.resolveTarget_sym_zero]
    rcases hCall with ⟨dq, bs, rfl⟩
    simp only [cliSpqrSendCoins_ccTable] at hLk
    cases hLk; simp only [callConvToCallSig?] at hSig; cases hSig
    exact FnSpecAt.ofAbiCallOk (abiSpec := memcpyUninitSpec dq bs) (by dsimp [memcpyUninitSpec]; omega)
      (fun _ => by dsimp [regsOfGpr, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => by dsimp [regsOfGpr, aapcs64GprVals]; exact Entails.rfl)
      (AbiCallOk.mono_ctx (Entails.trans hcoins_ctx (by unfold CoinsCodeCtx; sep_cancel))
        (memcpy_uninit_sym_ok dq bs hpl.sym_memcpy))
  · -- sym=3, cc=1: states_from_pb
    obtain ⟨htgt, hadd⟩ := callee_target_eq 3 (.sym "_RNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pb" false) (by decide +kernel) hd rfl
    dsimp only at htgt hadd ⊢; rw [htgt, hadd, LinkPlacement.resolveTarget_sym_zero]
    rcases hCall with ⟨pp, sr, pb, pa, sa, hst, rfl⟩
    simp only [cliSpqrSendCoins_ccTable] at hLk
    cases hLk; simp only [callConvToCallSig?] at hSig; cases hSig
    exact FnSpecAt.ofAbiCallOk_sret (abiSpec := bupdAbi (statesFromPbSpec F m.Heap m.Block pp sr pb pa sa
        B.statesFromPbPhys B.statesFromPbSlots B.statesFromPbStack)) hsn2
      (fun _ => by dsimp [bupdAbi, regsOfGpr, listAt, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => by dsimp [bupdAbi, regsOfGpr, listAt, aapcs64GprVals]; exact Entails.rfl)
      (ProofLib.Arm64.V5.abiCallOk_bupd_pre (deps.states_from_pb_ok pp sr pb pa sa hst))
  · -- sym=6, cc=3: coins_fill
    obtain ⟨htgt, hadd⟩ := callee_target_eq 6 (.sym "signal_session_coins_fill" false) (by decide +kernel) hd rfl
    dsimp only at htgt hadd ⊢; rw [htgt, hadd, LinkPlacement.resolveTarget_sym_zero]
    rcases hCall with ⟨dq, dst, np, old, tape, rfl⟩
    simp only [cliSpqrSendCoins_ccTable] at hLk
    cases hLk; simp only [callConvToCallSig?] at hSig; cases hSig
    exact FnSpecAt.ofAbiCallOk (abiSpec := coinsFillSpec pl dq dst np old tape) (by dsimp [coinsFillSpec]; omega)
      (fun _ => by dsimp [regsOfGpr, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => by dsimp [regsOfGpr, aapcs64GprVals]; exact Entails.rfl)
      (coins_fill_sym_ok dq dst np old tape hpl.coins hcoins_ctx)
  · -- sym=7, cc=1: mlkem_from_seed_stuck
    obtain ⟨htgt, hadd⟩ := callee_target_eq 7 (.sym mlkemFromSeedSym false) (by decide +kernel) hd rfl
    dsimp only at htgt hadd ⊢; rw [htgt, hadd, LinkPlacement.resolveTarget_sym_zero]
    rcases hCall with ⟨sp, sr, dq, seed, rfl⟩
    simp only [cliSpqrSendCoins_ccTable] at hLk
    cases hLk; simp only [callConvToCallSig?] at hSig; cases hSig
    have hAbi : AbiCallOk onExit (pl.symAddr mlkemFromSeedSym) ctx
        (mlkemFromSeedStuckAbi onExit pl sp sr dq seed B.mlkemFromSeedStack) := by
      intro rb cap hsp hcap
      dsimp only [mlkemFromSeedStuckAbi]
      refine Reaches.mono_pre (by sep_perm : _ ⊢
        ⌜rb.x0 = sp ∧ rb.x8 = sr ∧ ¬ Mlkem768FromSeedTerminates seed ∧
          sp.toNat + 64 ≤ 2 ^ 64 ∧ sr.toNat + 2400 ≤ 2 ^ 64⌝ ∗ _)
        (Reaches.pure_left fun ⟨hx0, hx8, hnt, hsb, hsr⟩ => ?_)
      have hcall := deps.mlkem_from_seed_stuck hmlkem rb sp sr dq seed cap hsp hcap hx0 hx8 hnt hsb hsr
      exact Reaches.mono_pre (by sep_perm) (reaches_to_any_post_with_cont _ hcall)
    exact FnSpecAt.ofAbiCallOk_sret (abiSpec := bupdAbi (mlkemFromSeedStuckAbi onExit pl sp sr dq seed B.mlkemFromSeedStack)) hsn_fs
      (fun _ => by dsimp [bupdAbi, regsOfGpr, listAt, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => by dsimp [bupdAbi, regsOfGpr, listAt, aapcs64GprVals]; exact Entails.rfl)
      (ProofLib.Arm64.V5.abiCallOk_bupd_pre hAbi)
  · -- sym=9, cc=5: rust_no_alloc_shim
    obtain ⟨htgt, hadd⟩ := callee_target_eq 9 (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) (by decide +kernel) hd rfl
    dsimp only at htgt hadd ⊢; rw [htgt, hadd, LinkPlacement.resolveTarget_sym_zero]
    subst hCall
    simp only [cliSpqrSendCoins_ccTable] at hLk
    cases hLk; simp only [callConvToCallSig?] at hSig; cases hSig
    exact FnSpecAt.ofAbiCallOk (abiSpec := rustNoAllocShimSpec) (by dsimp [rustNoAllocShimSpec]; omega)
      (fun _ => by dsimp [regsOfGpr, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => by dsimp [regsOfGpr, aapcs64GprVals]; exact Entails.rfl)
      (deps.runtime.rust_no_alloc_shim_ok hrt_ctx)
  · -- sym=19, cc=3: rust_alloc_zeroed
    obtain ⟨htgt, hadd⟩ := callee_target_eq 19 (.sym "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed" false) (by decide +kernel) hd rfl
    dsimp only at htgt hadd ⊢; rw [htgt, hadd, LinkPlacement.resolveTarget_sym_zero]
    rcases hCall with ⟨pa, sa, rfl⟩
    simp only [cliSpqrSendCoins_ccTable] at hLk
    cases hLk; simp only [callConvToCallSig?] at hSig; cases hSig
    exact FnSpecAt.ofAbiCallOk (abiSpec := rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa (Nat.max 48 callocStack)) hsn4
      (fun _ => by dsimp [regsOfGpr, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => by dsimp [regsOfGpr, aapcs64GprVals]; exact Entails.rfl)
      (deps.runtime.rust_alloc_zeroed_ok m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa callocStack
        hrt_ctx (pdeps.calloc_ok pa sa))
  · -- sym=20, cc=8: mlkem_encaps1_stuck
    obtain ⟨htgt, hadd⟩ := callee_target_eq 20 (.sym mlkemEncaps1Sym false) (by decide +kernel) hd rfl
    dsimp only at htgt hadd ⊢; rw [htgt, hadd, LinkPlacement.resolveTarget_sym_zero]
    rcases hCall with ⟨hp, rp, esp, ssp, sr, dqh, dqr, hdr, rand, rfl⟩
    simp only [cliSpqrSendCoins_ccTable] at hLk
    cases hLk; simp only [callConvToCallSig?] at hSig; cases hSig
    have hAbi : AbiCallOk onExit (pl.symAddr mlkemEncaps1Sym) ctx
        (mlkemEncaps1StuckAbi onExit pl hp rp esp ssp sr dqh dqr hdr rand B.mlkemEncaps1Stack) := by
      intro rb cap hsp hcap
      dsimp only [mlkemEncaps1StuckAbi]
      refine Reaches.mono_pre (by sep_perm : _ ⊢
        ⌜rb.x0 = hp ∧ rb.x1 = BitVec.ofNat 64 hdr.length ∧ rb.x2 = rp ∧
          rb.x3 = esp ∧ rb.x4 = 2080#64 ∧ rb.x5 = ssp ∧ rb.x6 = 32#64 ∧ rb.x8 = sr ∧
          ¬ Mlkem768Encaps1Terminates hdr ∧ hdr.length < 2 ^ 64 ∧
          hp.toNat + hdr.length ≤ 2 ^ 64 ∧ rp.toNat + 32 ≤ 2 ^ 64 ∧
          esp.toNat + 2080 ≤ 2 ^ 64 ∧ ssp.toNat + 32 ≤ 2 ^ 64 ∧ sr.toNat + 961 ≤ 2 ^ 64⌝ ∗ _)
        (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx8, hnt, hlt, hhb, hrb, heb, hsb, hsr⟩ => ?_)
      have hcall := deps.mlkem_encaps1_stuck hmlkem rb hp rp esp ssp sr dqh dqr hdr rand cap
        hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx8 hnt hlt hhb hrb heb hsb hsr
      exact Reaches.mono_pre (by sep_perm) (reaches_to_any_post_with_cont _ hcall)
    exact FnSpecAt.ofAbiCallOk_sret (abiSpec := bupdAbi (mlkemEncaps1StuckAbi onExit pl hp rp esp ssp sr dqh dqr hdr rand B.mlkemEncaps1Stack)) hsn_ec
      (fun _ => by dsimp [bupdAbi, regsOfGpr, listAt, aapcs64GprVals]; exact Entails.rfl)
      (fun _ _ => by dsimp [bupdAbi, regsOfGpr, listAt, aapcs64GprVals]; exact Entails.rfl)
      (ProofLib.Arm64.V5.abiCallOk_bupd_pre hAbi)
  · exact False.elim hCall

private theorem frame_pure_pre {φ : Prop} {P A Frame : SepProp}
    (hφ : φ) (h : P ⊢ A ∗ Frame) : P ⊢ (⌜φ⌝ ∗ A) ∗ Frame :=
  Entails.trans (pure_sepConj_intro_left hφ h) (Entails.of_eq (sepConj_assoc _ _ _).symm)

private theorem wp_reloc_open {Q : SepProp} {sz : Nat} {P : BitVec 64 → SepProp} {ptr : BitVec 64}
    {rest : SepProp} (hrel : SpqrSendReloc.Relocatable sz P) (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp), bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst) →
      (ptsTo ptr .full bs ∗ H ∗ rest) ⊢ Q) :
    (P ptr ∗ rest) ⊢ Q := by
  refine Entails.trans (sepConj_mono (hrel ptr hbnd) Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bs => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun H => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hlen, hclose⟩ => ?_
  rw [sepConj_assoc]
  exact hk bs H hlen hclose

private theorem call_sret {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : Nat} {argVars : List ProofLib.V4.VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {Pre Frame : SepProp}
    {abi : AbiSpec} {x8 : BitVec 64} {xs : List (BitVec 64)}
    (hPre : Pre ⊢ abi.pre (regsOfGpr xs x8) ∗ Frame)
    (hCall : envCtx.calls sym cc (mkV4AbiSret cc xs.length abi))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64) ++ [.int .w64 x8])
    (hCont : (abi.post (regsOfGpr xs x8) {} ∗ Frame) ⊢
      ProofLib.V4.wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    Pre ⊢ ProofLib.V4.wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit) (F := Frame) (hCall := hCall) ?_ ?_
  · refine Entails.trans hPre (sepConj_mono ?_ Entails.rfl)
    rw [hArgs, show xs.map (Val.int .w64) ++ [.int .w64 x8] = (xs ++ [x8]).map (Val.int .w64) by simp]
    dsimp only [mkV4AbiSret, mkV4SretSpec, mkV4GprSpec]
    rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 (by simp),
        List.reverse_append, List.reverse_singleton, List.singleton_append]
    dsimp only; rw [List.reverse_reverse]; exact Entails.rfl
  · intro rets
    rw [hArgs, show xs.map (Val.int .w64) ++ [.int .w64 x8] = (xs ++ [x8]).map (Val.int .w64) by simp]
    dsimp only [mkV4AbiSret, mkV4SretSpec, mkV4GprSpec]
    rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 (by simp)]
    exact ProofLib.Arm64.V4.Bridges.matchGprList_sep_elim0
      (Q := fun rs => ProofLib.V4.wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rs.reverse ++ env) k)
      (by rw [List.reverse_append, List.reverse_singleton, List.singleton_append]; dsimp only
          rw [List.reverse_reverse]; exact hCont)

private theorem call_sret_bupd {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : Nat} {argVars : List ProofLib.V4.VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {Pre Pre1 Frame : SepProp}
    {abi : AbiSpec} {x8 : BitVec 64} {xs : List (BitVec 64)}
    (hSplit : Pre ⊢ Pre1 ∗ Frame)
    (hPre : Pre1 ⊢ |==> abi.pre (regsOfGpr xs x8))
    (hCall : envCtx.calls sym cc (mkV4AbiSret cc xs.length (bupdAbi abi)))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64) ++ [.int .w64 x8])
    (hCont : (abi.post (regsOfGpr xs x8) {} ∗ Frame) ⊢
      ProofLib.V4.wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    Pre ⊢ ProofLib.V4.wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k :=
  call_sret (abi := bupdAbi abi) (Entails.trans hSplit (sepConj_mono hPre Entails.rfl)) hCall hArgs hCont

private theorem call_gpr1 {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : Nat} {argVars : List ProofLib.V4.VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {Pre Frame : SepProp}
    {abi : AbiSpec} {xs : List (BitVec 64)}
    (hPre : Pre ⊢ abi.pre (regsOfGpr xs) ∗ Frame)
    (hCall : envCtx.calls sym cc (mkV4Abi1 cc xs.length abi))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hCont : ∀ r0 : BitVec 64, (abi.post (regsOfGpr xs) { x0 := r0 } ∗ Frame) ⊢
      ProofLib.V4.wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 r0 :: env) k) :
    Pre ⊢ ProofLib.V4.wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit) (F := Frame) (hCall := hCall) ?_ ?_
  · refine Entails.trans hPre (sepConj_mono ?_ Entails.rfl)
    rw [hArgs]; dsimp only [mkV4Abi1, mkV4GprSpec]
    rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 rfl]; exact Entails.rfl
  · intro rets
    rw [hArgs]; dsimp only [mkV4Abi1, mkV4GprSpec]
    rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 rfl]
    exact ProofLib.Arm64.V4.Bridges.matchGprList_sep_elim1
      (Q := fun rs => ProofLib.V4.wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rs.reverse ++ env) k)
      (fun r0 => hCont r0)

private theorem call_void {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : Nat} {argVars : List ProofLib.V4.VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {Pre Frame : SepProp}
    {abi : AbiSpec} {xs : List (BitVec 64)}
    (hPre : Pre ⊢ abi.pre (regsOfGpr xs) ∗ Frame)
    (hCall : envCtx.calls sym cc (mkV4AbiVoid cc xs.length abi))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hCont : (abi.post (regsOfGpr xs) {} ∗ Frame) ⊢
      ProofLib.V4.wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    Pre ⊢ ProofLib.V4.wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit) (F := Frame) (hCall := hCall) ?_ ?_
  · refine Entails.trans hPre (sepConj_mono ?_ Entails.rfl)
    rw [hArgs]; dsimp only [mkV4AbiVoid, mkV4GprSpec]
    rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 rfl]; exact Entails.rfl
  · intro rets
    rw [hArgs]; dsimp only [mkV4AbiVoid, mkV4GprSpec]
    rw [ProofLib.Arm64.V4.Bridges.matchGprList_map_w64 rfl]
    exact ProofLib.Arm64.V4.Bridges.matchGprList_sep_elim0
      (Q := fun rs => ProofLib.V4.wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rs.reverse ++ env) k)
      hCont

private theorem uninit_split6 (base : BitVec 64) {n1 n2 n3 n4 n5 n6 : Nat}
    (hsum : n1 + (n2 + (n3 + (n4 + (n5 + n6)))) ≤ 2 ^ 64) :
    ptsToUninit base (n1 + (n2 + (n3 + (n4 + (n5 + n6))))) =
      (ptsToUninit base n1 ∗
       ptsToUninit (base + BitVec.ofNat 64 n1) n2 ∗
       ptsToUninit (base + BitVec.ofNat 64 (n1 + n2)) n3 ∗
       ptsToUninit (base + BitVec.ofNat 64 (n1 + n2 + n3)) n4 ∗
       ptsToUninit (base + BitVec.ofNat 64 (n1 + n2 + n3 + n4)) n5 ∗
       ptsToUninit (base + BitVec.ofNat 64 (n1 + n2 + n3 + n4 + n5)) n6) := by
  rw [AtomSep.ptsToUninit_add hsum,
      AtomSep.ptsToUninit_add (by omega),
      AtomSep.ptsToUninit_add (by omega),
      AtomSep.ptsToUninit_add (by omega),
      AtomSep.ptsToUninit_add (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem b7_stuck_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (callocStack : Nat) (ab : AllocaId → BitVec 64) (tp : BitVec 64)
    (sretPtr nextPtr : BitVec 64) (dqTape : Dfrac) (tape : List (BitVec 8))
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (bs920 : List (BitVec 8)) {R : SepProp}
    (hab_off : ∀ (off n : Nat), off + n ≤ 0x1f20 → (ab 0 + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64)
    (hbs920 : bs920.length = 920)
    (hdiv_fs : ¬ Mlkem768FromSeedTerminates ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩) :
    (StatesBodyOwn m.Block (ab 0 + 2392#64) .full (.keysUnsampled s) ∗
     ptsToU64 (ab 0 + 4704#64) .full 2#64 ∗
     ptsTo (ab 0 + 4712#64) .full (bs920.take 16) ∗
     ptsTo (ab 0 + 4728#64) .full ((bs920.drop 16).take 8) ∗
     ptsTo (ab 0 + 4736#64) .full (bs920.drop 24) ∗
     ptsToUninit (ab 0 + 3880#64) 824 ∗
     ptsToUninit (ab 0 + 5632#64) 2336 ∗
     CoinsState pl dqTape nextPtr tape ∗ StuckCont onExit pl ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased (stuckEnvCtx pl m F K B callocStack) { tlsBase := tp }
      cliSpqrSendCoins_l2 ab
      (fun _ => |==> (allocaRes cliSpqrSendCoins_l2.allocas ab ∗ ⌜False⌝))
      (fun _ => |==> (allocaRes cliSpqrSendCoins_l2.allocas ab ∗ ⌜False⌝))
      (fun out _ => onExit out) 7
      [.int .w64 sretPtr, .int .w64 (ab 0 + 4704#64), .int .w64 (ab 0 + 7968#64),
       .int .w64 (ab 0 + 2384#64), .int .w64 (ab 0 + 4192#64)] := by
  dsimp only [StatesBodyOwn, UnchunkedKeysUnsampledOwn]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun tail864 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
  rw [sepConj_assoc, sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
  sep_rw [authenticatorOwn_to_chunks m.Block (ab 0 + 2392#64) s.uc.auth]
  iterate 4 (rw [sepExists_sepConj_left]; refine sepExists_elim fun _ => ?_)
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, ha0_len, ha1_len, ha2_len⟩ => ?_
  rw [show ab 0 + 2392#64 + 16#64 = ab 0 + 2408#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 2392#64 + 32#64 = ab 0 + 2424#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 2392#64 + 48#64 = ab 0 + 2440#64 by simp only [BitVec.add_assoc]; rfl]
  -- Carve [3880..4704) around 4056 (8B) and 4192 (64B = 4×16B)
  prog_alloca_split (ab 0 + 3880#64) into [176, 8, 128, 16, 16, 16, 16, 448]
  -- Carve [5632..7968) around 5632..7104 (1472B), 7104..7136 (32B), 7136..7192 (16+16+16+8), 7536..7600 (4×16B)
  prog_alloca_split (ab 0 + 5632#64) into [1472, 32, 16, 16, 16, 8, 344, 16, 16, 16, 16, 368]
  rw [show ab 0 + 3880#64 + 176#64 = ab 0 + 4056#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 3880#64 + 312#64 = ab 0 + 4192#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 3880#64 + 328#64 = ab 0 + 4208#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 3880#64 + 344#64 = ab 0 + 4224#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 3880#64 + 360#64 = ab 0 + 4240#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 5632#64 + 1472#64 = ab 0 + 7104#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 5632#64 + 1504#64 = ab 0 + 7136#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 5632#64 + 1520#64 = ab 0 + 7152#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 5632#64 + 1536#64 = ab 0 + 7168#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 5632#64 + 1552#64 = ab 0 + 7184#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 5632#64 + 1904#64 = ab 0 + 7536#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 5632#64 + 1920#64 = ab 0 + 7552#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 5632#64 + 1936#64 = ab 0 + 7568#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 5632#64 + 1952#64 = ab 0 + 7584#64 by simp only [BitVec.add_assoc]; rfl]
  prog_steps 30
  -- Rejoin 4×16B zeros at ab 0 + 7536 into List.replicate 64 0#8
  have hz64 : (ptsTo (ab 0 + 7536#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsTo (ab 0 + 7552#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsTo (ab 0 + 7568#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsTo (ab 0 + 7584#64) .full (Val.encodeLE .w128 (.v128 0#128))) =
      ptsTo (ab 0 + 7536#64) .full (List.replicate 64 0#8) := by
    have hz : (Val.encodeLE .w128 (.v128 0#128)).length = 16 := by decide
    have hcat : List.replicate 64 (0#8 : BitVec 8) =
        Val.encodeLE .w128 (.v128 0#128) ++ (Val.encodeLE .w128 (.v128 0#128) ++
          (Val.encodeLE .w128 (.v128 0#128) ++ Val.encodeLE .w128 (.v128 0#128))) := by decide
    rw [hcat, AtomSep.ptsTo_append (by simp [hz]), hz,
        AtomSep.ptsTo_append (by simp [hz]), hz,
        AtomSep.ptsTo_append (by simp [hz]), hz]
    simp only [BitVec.add_assoc]; rfl
  sep_rw [hz64]
  apply call_gpr1 (xs := [ab 0 + 7536#64, 64#64])
    (abi := coinsFillSpec pl dqTape (ab 0 + 7536#64) nextPtr (List.replicate 64 0#8) tape)
  · dsimp only [coinsFillSpec, regsOfGpr, listAt]
    apply frame_pure_pre ⟨rfl, rfl, hab_off 7536 64 (by decide)⟩
    sep_frame; exact Entails.rfl
  · dsimp only [stuckEnvCtx]; exact ⟨dqTape, ab 0 + 7536#64, nextPtr, List.replicate 64 0#8, tape, rfl⟩
  · rfl
  · intro _
    dsimp only [coinsFillSpec, regsOfGpr, listAt]
    let seedBs := (coinsDraw tape 64).1
    have hseed_len : seedBs.length = 64 := coinsDraw_fst_length tape 64
    have hs0 : (seedBs.take 16).length = 16 := by simp [hseed_len]
    have hs1 : ((seedBs.drop 16).take 16).length = 16 := by simp [hseed_len]
    have hs2 : ((seedBs.drop 32).take 16).length = 16 := by simp [hseed_len]
    have hs3 : (seedBs.drop 48).length = 16 := by simp [hseed_len]
    have hseed_split : ∀ p : BitVec 64,
        ptsTo p .full seedBs =
          (ptsTo p .full (seedBs.take 16) ∗
           ptsTo (p + 16#64) .full ((seedBs.drop 16).take 16) ∗
           ptsTo (p + 32#64) .full ((seedBs.drop 32).take 16) ∗
           ptsTo (p + 48#64) .full (seedBs.drop 48)) := by
      intro p
      have hcat : seedBs = seedBs.take 16 ++ ((seedBs.drop 16).take 16 ++
          ((seedBs.drop 32).take 16 ++ seedBs.drop 48)) := by
        have c1 := (List.take_append_drop 16 seedBs).symm
        have c2 := (List.take_append_drop 16 (seedBs.drop 16)).symm
        have c3 := (List.take_append_drop 16 (seedBs.drop 32)).symm
        rw [List.drop_drop] at c2 c3; conv => lhs; rw [c1, c2, c3]
      conv => lhs; rw [hcat]
      rw [AtomSep.ptsTo_append (by simp [hs0, hs1, hs2, hs3]), hs0,
          AtomSep.ptsTo_append (by simp [hs1, hs2, hs3]), hs1,
          AtomSep.ptsTo_append (by simp [hs2, hs3]), hs2]
      simp only [BitVec.add_assoc]; rfl
    sep_rw [hseed_split (ab 0 + 7536#64)]
    rw [show ab 0 + 7536#64 + 16#64 = ab 0 + 7552#64 by simp only [BitVec.add_assoc]; rfl,
        show ab 0 + 7536#64 + 32#64 = ab 0 + 7568#64 by simp only [BitVec.add_assoc]; rfl,
        show ab 0 + 7536#64 + 48#64 = ab 0 + 7584#64 by simp only [BitVec.add_assoc]; rfl]
    prog_steps 16
    have hrt : ∀ {bs : List (BitVec 8)}, bs.length = 16 →
        Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 bs))) = bs := by
      intro bs hlen
      simp only [List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 16)]
      exact ProofLib.V4.Val.encodeLE_decodeLE .w128 hlen
    rw [hrt hs0, hrt hs1, hrt hs2, hrt hs3]
    have hrejoin_seed := (hseed_split (ab 0 + 4192#64)).symm
    rw [show ab 0 + 4192#64 + 16#64 = ab 0 + 4208#64 by simp only [BitVec.add_assoc]; rfl,
        show ab 0 + 4192#64 + 32#64 = ab 0 + 4224#64 by simp only [BitVec.add_assoc]; rfl,
        show ab 0 + 4192#64 + 48#64 = ab 0 + 4240#64 by simp only [BitVec.add_assoc]; rfl] at hrejoin_seed
    sep_rw [hrejoin_seed]
    apply call_sret_bupd (xs := [ab 0 + 4192#64]) (x8 := ab 0 + 4704#64)
      (Pre1 := ptsToU64 (ab 0 + 4704#64) .full 2#64 ∗
        ptsTo (ab 0 + 4712#64) .full (bs920.take 16) ∗
        ptsTo (ab 0 + 4728#64) .full ((bs920.drop 16).take 8) ∗
        ptsTo (ab 0 + 4736#64) .full (bs920.drop 24) ∗
        ptsToUninit (ab 0 + 5632#64) 1472 ∗
        ptsTo (ab 0 + 4192#64) .full seedBs ∗ StuckCont onExit pl)
      (abi := mlkemFromSeedStuckAbi onExit pl (ab 0 + 4192#64) (ab 0 + 4704#64) .full
        ⟨seedBs, hseed_len⟩ B.mlkemFromSeedStack)
    · sep_frame; exact Entails.rfl
    · have h1 : ptsToU64 (ab 0 + 4704#64) .full 2#64 ⊢ |==> ptsToUninit (ab 0 + 4704#64) 8 := by
        have := AtomSep.ptsTo_uninit_of_full (ab 0 + 4704#64) (leBytes64 2#64)
        rwa [show (leBytes64 2#64).length = 8 from by simp [leBytes64]] at this
      have h2 : ptsTo (ab 0 + 4712#64) .full (bs920.take 16) ⊢ |==> ptsToUninit (ab 0 + 4712#64) 16 := by
        have := AtomSep.ptsTo_uninit_of_full (ab 0 + 4712#64) (bs920.take 16)
        rwa [show (bs920.take 16).length = 16 by simp [hbs920]] at this
      have h3 : ptsTo (ab 0 + 4728#64) .full ((bs920.drop 16).take 8) ⊢ |==> ptsToUninit (ab 0 + 4728#64) 8 := by
        have := AtomSep.ptsTo_uninit_of_full (ab 0 + 4728#64) ((bs920.drop 16).take 8)
        rwa [show ((bs920.drop 16).take 8).length = 8 by simp [hbs920]] at this
      have h4 : ptsTo (ab 0 + 4736#64) .full (bs920.drop 24) ⊢ |==> ptsToUninit (ab 0 + 4736#64) 896 := by
        have := AtomSep.ptsTo_uninit_of_full (ab 0 + 4736#64) (bs920.drop 24)
        rwa [show (bs920.drop 24).length = 896 by simp [hbs920]] at this
      sep_rw [h1]; sep_rw [h2]; sep_rw [h3]; sep_rw [h4]
      sep_rw [AtomSep.ptsToUninit_coalesce_entails (addr1 := ab 0 + 4736#64) (addr2 := ab 0 + 5632#64) (m := 896) (n := 1472) (by simp only [BitVec.add_assoc]; rfl)]
      sep_rw [AtomSep.ptsToUninit_coalesce_entails (addr1 := ab 0 + 4728#64) (addr2 := ab 0 + 4736#64) (m := 8) (n := 2368) (by simp only [BitVec.add_assoc]; rfl)]
      sep_rw [AtomSep.ptsToUninit_coalesce_entails (addr1 := ab 0 + 4712#64) (addr2 := ab 0 + 4728#64) (m := 16) (n := 2376) (by simp only [BitVec.add_assoc]; rfl)]
      sep_rw [AtomSep.ptsToUninit_coalesce_entails (addr1 := ab 0 + 4704#64) (addr2 := ab 0 + 4712#64) (m := 8) (n := 2392) (by simp only [BitVec.add_assoc]; rfl)]
      dsimp only [mlkemFromSeedStuckAbi, regsOfGpr, listAt]
      exact Entails.trans (pure_sepConj_intro_left ⟨rfl, rfl, hdiv_fs,
        hab_off 4192 64 (by decide), hab_off 4704 2400 (by decide)⟩ Entails.rfl) (bupd_intro _)
    · dsimp only [stuckEnvCtx]; exact ⟨ab 0 + 4192#64, ab 0 + 4704#64, .full, ⟨seedBs, hseed_len⟩, rfl⟩
    · rfl
    · dsimp only [mlkemFromSeedStuckAbi]
      exact pure_sepConj_elim_left False.elim

private theorem b23_stuck_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (callocStack : Nat) (ab : AllocaId → BitVec 64) (tp : BitVec 64)
    (sretPtr vn0 nextPtr : BitVec 64) (dqTape : Dfrac) (tape : List (BitVec 8))
    (pa2 sa2 : Nat)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (bs920 : List (BitVec 8)) {R : SepProp}
    (hab_off : ∀ (off n : Nat), off + n ≤ 0x1f20 → (ab 0 + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64)
    (hbs920 : bs920.length = 920)
    (hpa2 : headerReceivedStuckPhys ≤ pa2) (hsa2 : headerReceivedStuckSlots ≤ sa2)
    (hhdr_len : s.uc.hdr.length = 64)
    (hdiv_ec : ¬ Mlkem768Encaps1Terminates s.uc.hdr) :
    (StatesBodyOwn m.Block (ab 0 + 2392#64) .full (.headerReceived s) ∗
     ptsToU64 (ab 0 + 4704#64) .full 8#64 ∗
     ptsTo (ab 0 + 4712#64) .full (bs920.take 16) ∗
     ptsTo (ab 0 + 4728#64) .full ((bs920.drop 16).take 8) ∗
     ptsTo (ab 0 + 4736#64) .full (bs920.drop 24) ∗
     ptsToUninit (ab 0 + 3880#64) 824 ∗
     ptsToUninit (ab 0 + 5632#64) 2336 ∗
     CoinsState pl dqTape nextPtr tape ∗ m.Heap pa2 sa2 ∗ StuckCont onExit pl ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased (stuckEnvCtx pl m F K B callocStack) { tlsBase := tp }
      cliSpqrSendCoins_l2 ab
      (fun _ => |==> (allocaRes cliSpqrSendCoins_l2.allocas ab ∗ ⌜False⌝))
      (fun _ => |==> (allocaRes cliSpqrSendCoins_l2.allocas ab ∗ ⌜False⌝))
      (fun out _ => onExit out) 23
      [.int .w64 sretPtr, .int .w64 vn0, .int .w64 (ab 0 + 4704#64),
       .int .w64 (ab 0 + 7968#64), .int .w64 (ab 0 + 2384#64), .int .w64 (ab 0 + 4192#64)] := by
  dsimp only [StatesBodyOwn, UnchunkedHeaderReceivedOwn]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun tail440 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
  rw [sepConj_assoc, sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
  sep_rw [authenticatorOwn_to_chunks m.Block (ab 0 + 2392#64) s.uc.auth]
  iterate 4 (rw [sepExists_sepConj_left]; refine sepExists_elim fun _ => ?_)
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, ha0_len, ha1_len, ha2_len⟩ => ?_
  rw [show ab 0 + 2392#64 + 16#64 = ab 0 + 2408#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 2392#64 + 32#64 = ab 0 + 2424#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 2392#64 + 48#64 = ab 0 + 2440#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 2392#64 + 72#64 = ab 0 + 2464#64 by simp only [BitVec.add_assoc]; rfl]
  rw [show SpqrByteVecOwn m.Block (ab 0 + 2440#64) .full s.uc.hdr =
      RustVecU8Own m.Block (ab 0 + 2440#64) .full s.uc.hdr from rfl]
  have hhdr_unpack : RustVecU8Own m.Block (ab 0 + 2440#64) .full s.uc.hdr ⊢
      ∃ₛ hdrCap hdrPtr, ⌜64 ≤ hdrCap ∧ hdrCap < 2 ^ 63 ∧ hdrPtr ≠ 0#64 ∧ hdrPtr.toNat + hdrCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ab 0 + 2440#64) .full (BitVec.ofNat 64 hdrCap) ∗
        ptsToU64 (ab 0 + 2448#64) .full hdrPtr ∗
        ptsToU64 (ab 0 + 2456#64) .full 64#64 ∗
        ptsTo hdrPtr .full s.uc.hdr := by
    unfold RustVecU8Own
    refine sepExists_elim fun hdrCap => sepExists_elim fun hdrPtr =>
      pure_sepConj_elim_left fun ⟨_, hle, hlt, hne, hbnd⟩ => ?_
    have hcap_ne : hdrCap ≠ 0 := by omega
    simp only [hcap_ne, ↓reduceIte]
    rw [hhdr_len, show ab 0 + 2440#64 + 8#64 = ab 0 + 2448#64 by simp only [BitVec.add_assoc]; rfl,
        show ab 0 + 2440#64 + 16#64 = ab 0 + 2456#64 by simp only [BitVec.add_assoc]; rfl,
        show BitVec.ofNat 64 64 = 64#64 from rfl]
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ hdrCap)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ hdrPtr)
    exact pure_sepConj_intro_left ⟨by omega, hlt, hne, hbnd⟩ (by sep_cancel)
  sep_rw [hhdr_unpack]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun hdrCap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun hdrPtr => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hhdr_cap_ge, hhdr_cap_lt, hhdr_ne, hhdr_bnd⟩ => ?_
  -- Carve [3880..4704) around 4056 (8B) and 4192..4240 (3×16B)
  prog_alloca_split (ab 0 + 3880#64) into [176, 8, 128, 16, 16, 16, 464]
  -- Carve [5632..7968) around 5632..5665 (33B), 7136..7168 (2×16B), 7536..7568 (2×16B)
  prog_alloca_split (ab 0 + 5632#64) into [33, 1471, 16, 16, 368, 16, 16, 400]
  rw [show ab 0 + 3880#64 + 176#64 = ab 0 + 4056#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 3880#64 + 312#64 = ab 0 + 4192#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 3880#64 + 328#64 = ab 0 + 4208#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 3880#64 + 344#64 = ab 0 + 4224#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 5632#64 + 1504#64 = ab 0 + 7136#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 5632#64 + 1520#64 = ab 0 + 7152#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 5632#64 + 1904#64 = ab 0 + 7536#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 5632#64 + 1920#64 = ab 0 + 7552#64 by simp only [BitVec.add_assoc]; rfl]
  prog_steps 27
  have hz32 : (ptsTo (ab 0 + 7136#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsTo (ab 0 + 7152#64) .full (Val.encodeLE .w128 (.v128 0#128))) =
      ptsTo (ab 0 + 7136#64) .full (List.replicate 32 0#8) := by
    have hz : (Val.encodeLE .w128 (.v128 0#128)).length = 16 := by decide
    have hcat : List.replicate 32 (0#8 : BitVec 8) =
        Val.encodeLE .w128 (.v128 0#128) ++ Val.encodeLE .w128 (.v128 0#128) := by decide
    rw [hcat, AtomSep.ptsTo_append (by simp [hz]), hz]; simp only [BitVec.add_assoc]; rfl
  sep_rw [hz32]
  apply call_gpr1 (xs := [ab 0 + 7136#64, 32#64])
    (abi := coinsFillSpec pl dqTape (ab 0 + 7136#64) nextPtr (List.replicate 32 0#8) tape)
  · dsimp only [coinsFillSpec, regsOfGpr, listAt]
    apply frame_pure_pre ⟨rfl, rfl, hab_off 7136 32 (by decide)⟩
    sep_frame; exact Entails.rfl
  · dsimp only [stuckEnvCtx]; exact ⟨dqTape, ab 0 + 7136#64, nextPtr, List.replicate 32 0#8, tape, rfl⟩
  · rfl
  · intro _
    dsimp only [coinsFillSpec, regsOfGpr, listAt]
    apply call_void (xs := []) (abi := rustNoAllocShimSpec)
    · dsimp only [rustNoAllocShimSpec, regsOfGpr, listAt]
      rw [AtomSep.emp_sepConj]; exact Entails.rfl
    · dsimp only [stuckEnvCtx]; rfl
    · rfl
    · prog_steps 1
      unfold headerReceivedStuckPhys at hpa2; unfold headerReceivedStuckSlots at hsa2
      apply call_gpr1 (xs := [2080#64, 1#64])
        (abi := rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa2 sa2 (Nat.max 48 callocStack))
      · dsimp only [rdlAllocZeroedSpec, regsOfGpr, listAt]
        apply frame_pure_pre ⟨by decide, by decide, by decide, by decide,
          by change mallocPhysCost 2080 ≤ pa2; omega,
          by change mallocSlotsCost 2080 ≤ sa2; omega⟩
        sep_frame; exact Entails.rfl
      · dsimp only [stuckEnvCtx]; exact ⟨pa2, sa2, rfl⟩
      · rfl
      · intro esPtr
        dsimp only [rdlAllocZeroedSpec, regsOfGpr, listAt]
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hes_ne, _, _, hes_bnd⟩ => ?_
        prog_steps 3
        split
        · rename_i hbr; exfalso; simp only [beq_iff_eq] at hbr; exact hes_ne hbr
        · -- B24: rust_no_alloc_shim + rust_alloc_zeroed(32, 1)
          rw [show (2080#64).toNat = 2080 from rfl]
          prog_enter; prog_steps_block
          apply call_void (xs := []) (abi := rustNoAllocShimSpec)
          · dsimp only [rustNoAllocShimSpec, regsOfGpr, listAt]
            exact Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm) (sepConj_mono Entails.rfl Entails.rfl)
          · dsimp only [stuckEnvCtx]; rfl
          · rfl
          · prog_steps_block
            apply call_gpr1 (xs := [32#64, 1#64])
              (abi := rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX
                (pa2 - mallocPhysCost 2080) (sa2 - mallocSlotsCost 2080) (Nat.max 48 callocStack))
            · dsimp only [rdlAllocZeroedSpec, regsOfGpr, listAt]
              apply frame_pure_pre ⟨by decide, by decide, by decide, by decide,
                by change mallocPhysCost 32 ≤ pa2 - mallocPhysCost 2080; omega,
                by change mallocSlotsCost 32 ≤ sa2 - mallocSlotsCost 2080; omega⟩
              sep_frame; exact Entails.rfl
            · dsimp only [stuckEnvCtx]; exact ⟨pa2 - mallocPhysCost 2080, sa2 - mallocSlotsCost 2080, rfl⟩
            · rfl
            · intro ssPtr
              dsimp only [rdlAllocZeroedSpec, regsOfGpr, listAt]
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hss_ne, _, _, hss_bnd⟩ => ?_
              rw [show (32#64).toNat = 32 from rfl]
              prog_steps 3
              split
              · rename_i hbr; exfalso; simp only [beq_iff_eq] at hbr; exact hss_ne hbr
              · -- B25: copy 32B rand 7136 -> 7536, call mlkem_encaps1_stuck
                rw [List.length_replicate]
                let randBs := (coinsDraw tape 32).1
                have hrand_len : randBs.length = 32 := coinsDraw_fst_length tape 32
                have hr0 : (randBs.take 16).length = 16 := by simp [hrand_len]
                have hr1 : (randBs.drop 16).length = 16 := by simp [hrand_len]
                have hrand_split : ∀ p : BitVec 64,
                    ptsTo p .full randBs =
                      (ptsTo p .full (randBs.take 16) ∗ ptsTo (p + 16#64) .full (randBs.drop 16)) := by
                  intro p
                  have h1 := AtomSep.ptsTo_append (addr := p) (dq := .full)
                    (bs1 := randBs.take 16) (bs2 := randBs.drop 16) (by simp [hrand_len])
                  rw [List.take_append_drop, hr0] at h1; exact h1
                sep_rw [hrand_split (ab 0 + 7136#64)]
                rw [show ab 0 + 7136#64 + 16#64 = ab 0 + 7152#64 by simp only [BitVec.add_assoc]; rfl]
                prog_steps 20
                have hrt : ∀ {bs : List (BitVec 8)}, bs.length = 16 →
                    Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 bs))) = bs := by
                  intro bs hlen
                  simp only [List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 16)]
                  exact ProofLib.V4.Val.encodeLE_decodeLE .w128 hlen
                rw [hrt hr0, hrt hr1]
                have hrejoin_rand := (hrand_split (ab 0 + 7536#64)).symm
                rw [show ab 0 + 7536#64 + 16#64 = ab 0 + 7552#64 by simp only [BitVec.add_assoc]; rfl] at hrejoin_rand
                sep_rw [hrejoin_rand]
                apply call_sret_bupd
                  (xs := [hdrPtr, 64#64, ab 0 + 7536#64, esPtr, 2080#64, ssPtr, 32#64])
                  (x8 := ab 0 + 4704#64)
                  (Pre1 := ptsToU64 (ab 0 + 4704#64) .full 8#64 ∗
                    ptsTo (ab 0 + 4712#64) .full (bs920.take 16) ∗
                    ptsTo (ab 0 + 4728#64) .full ((bs920.drop 16).take 8) ∗
                    ptsTo (ab 0 + 4736#64) .full (bs920.drop 24) ∗
                    ptsToUninit (ab 0 + 5632#64) 33 ∗
                    ptsTo esPtr .full (List.replicate 2080 0#8) ∗
                    ptsTo ssPtr .full (List.replicate 32 0#8) ∗
                    ptsTo hdrPtr .full s.uc.hdr ∗
                    ptsTo (ab 0 + 7536#64) .full randBs ∗ StuckCont onExit pl)
                  (abi := mlkemEncaps1StuckAbi onExit pl hdrPtr (ab 0 + 7536#64) esPtr ssPtr
                    (ab 0 + 4704#64) .full .full s.uc.hdr ⟨randBs, hrand_len⟩ B.mlkemEncaps1Stack)
                · sep_frame; exact Entails.rfl
                · have h1 : ptsToU64 (ab 0 + 4704#64) .full 8#64 ⊢ |==> ptsToUninit (ab 0 + 4704#64) 8 := by
                    have := AtomSep.ptsTo_uninit_of_full (ab 0 + 4704#64) (leBytes64 8#64)
                    rwa [show (leBytes64 8#64).length = 8 from by simp [leBytes64]] at this
                  have h2 : ptsTo (ab 0 + 4712#64) .full (bs920.take 16) ⊢ |==> ptsToUninit (ab 0 + 4712#64) 16 := by
                    have := AtomSep.ptsTo_uninit_of_full (ab 0 + 4712#64) (bs920.take 16)
                    rwa [show (bs920.take 16).length = 16 by simp [hbs920]] at this
                  have h3 : ptsTo (ab 0 + 4728#64) .full ((bs920.drop 16).take 8) ⊢ |==> ptsToUninit (ab 0 + 4728#64) 8 := by
                    have := AtomSep.ptsTo_uninit_of_full (ab 0 + 4728#64) ((bs920.drop 16).take 8)
                    rwa [show ((bs920.drop 16).take 8).length = 8 by simp [hbs920]] at this
                  have h4 : ptsTo (ab 0 + 4736#64) .full (bs920.drop 24) ⊢ |==> ptsToUninit (ab 0 + 4736#64) 896 := by
                    have := AtomSep.ptsTo_uninit_of_full (ab 0 + 4736#64) (bs920.drop 24)
                    rwa [show (bs920.drop 24).length = 896 by simp [hbs920]] at this
                  have h5 : ptsTo esPtr .full (List.replicate 2080 0#8) ⊢ |==> ptsToUninit esPtr 2080 := by
                    have := AtomSep.ptsTo_uninit_of_full esPtr (List.replicate 2080 0#8)
                    rwa [List.length_replicate] at this
                  have h6 : ptsTo ssPtr .full (List.replicate 32 0#8) ⊢ |==> ptsToUninit ssPtr 32 := by
                    have := AtomSep.ptsTo_uninit_of_full ssPtr (List.replicate 32 0#8)
                    rwa [List.length_replicate] at this
                  sep_rw [h1]; sep_rw [h2]; sep_rw [h3]; sep_rw [h4]; sep_rw [h5]; sep_rw [h6]
                  sep_rw [AtomSep.ptsToUninit_coalesce_entails (addr1 := ab 0 + 4736#64) (addr2 := ab 0 + 5632#64) (m := 896) (n := 33) (by simp only [BitVec.add_assoc]; rfl)]
                  sep_rw [AtomSep.ptsToUninit_coalesce_entails (addr1 := ab 0 + 4728#64) (addr2 := ab 0 + 4736#64) (m := 8) (n := 929) (by simp only [BitVec.add_assoc]; rfl)]
                  sep_rw [AtomSep.ptsToUninit_coalesce_entails (addr1 := ab 0 + 4712#64) (addr2 := ab 0 + 4728#64) (m := 16) (n := 937) (by simp only [BitVec.add_assoc]; rfl)]
                  sep_rw [AtomSep.ptsToUninit_coalesce_entails (addr1 := ab 0 + 4704#64) (addr2 := ab 0 + 4712#64) (m := 8) (n := 953) (by simp only [BitVec.add_assoc]; rfl)]
                  dsimp only [mlkemEncaps1StuckAbi, regsOfGpr, listAt]
                  refine Entails.trans ?_ (bupd_intro _)
                  refine pure_sepConj_intro_left ⟨rfl, by rw [hhdr_len], rfl, rfl, rfl, rfl, rfl, rfl,
                    hdiv_ec, by omega, by omega, hab_off 7536 32 (by decide),
                    by simpa using hes_bnd, by simpa using hss_bnd, hab_off 4704 961 (by decide)⟩ ?_
                  change (ptsToUninit (ab 0 + 4704#64) 961 ∗ ptsToUninit ssPtr 32 ∗ ptsToUninit esPtr 2080 ∗
                    ptsTo hdrPtr .full s.uc.hdr ∗ ptsTo (ab 0 + 7536#64) .full randBs ∗ StuckCont onExit pl) ⊢
                    (ptsToUninit (ab 0 + 4704#64) 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗
                    ptsTo hdrPtr .full s.uc.hdr ∗ ptsTo (ab 0 + 7536#64) .full randBs ∗ StuckCont onExit pl)
                  sep_perm
                · dsimp only [stuckEnvCtx]
                  exact ⟨hdrPtr, ab 0 + 7536#64, esPtr, ssPtr, ab 0 + 4704#64, .full, .full, s.uc.hdr, ⟨randBs, hrand_len⟩, rfl⟩
                · simp [ProofLib.V4.envGetList, ProofLib.V4.envGet, ProofLib.V4.W.bits]
                · dsimp only [mlkemEncaps1StuckAbi]
                  exact pure_sepConj_elim_left False.elim

private theorem b6_stuck_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (callocStack : Nat) (ab : AllocaId → BitVec 64) (tp : BitVec 64)
    (sretPtr vn0 nextPtr : BitVec 64) (dqTape : Dfrac) (tape : List (BitVec 8))
    (pa2 sa2 : Nat) (st : States spqrPolyApi (spqrAuthApi F))
    (bs920 : List (BitVec 8)) (H920 : SepProp) {R : SepProp}
    (hab_off : ∀ (off n : Nat), off + n ≤ 0x1f20 → (ab 0 + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64)
    (hbs920 : bs920.length = 920)
    (hclose920 : ∀ dst : BitVec 64, dst.toNat + 920 ≤ 2 ^ 64 →
      (ptsTo dst .full bs920 ∗ H920) ⊢ StatesBodyOwn m.Block dst .full st)
    (hpa2 : headerReceivedStuckPhys ≤ pa2) (hsa2 : headerReceivedStuckSlots ≤ sa2)
    (hst_cases :
      (∃ s, st = .keysUnsampled s ∧
        ¬ Mlkem768FromSeedTerminates ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩) ∨
      (∃ s, st = .headerReceived s ∧ s.uc.hdr.length = 64 ∧ ¬ Mlkem768Encaps1Terminates s.uc.hdr)) :
    (ptsTo (ab 0 + 2352#64) .full (bs920.take 16) ∗
     ptsTo (ab 0 + 2368#64) .full ((bs920.drop 16).take 8) ∗
     ptsToU64 (ab 0 + 4704#64) .full (statesTagWord st) ∗
     ptsTo (ab 0 + 4712#64) .full (bs920.take 16) ∗
     ptsTo (ab 0 + 4728#64) .full ((bs920.drop 16).take 8) ∗
     ptsTo (ab 0 + 4736#64) .full (bs920.drop 24) ∗ H920 ∗
     ptsToUninit (ab 0 + 2376#64) 16 ∗
     ptsToUninit (ab 0 + 2392#64) 920 ∗
     ptsToUninit (ab 0 + 3312#64) 560 ∗
     ptsToUninit (ab 0 + 3880#64) 824 ∗
     ptsToUninit (ab 0 + 5632#64) 2336 ∗
     ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗
     CoinsState pl dqTape nextPtr tape ∗ m.Heap pa2 sa2 ∗ StuckCont onExit pl ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased (stuckEnvCtx pl m F K B callocStack) { tlsBase := tp }
      cliSpqrSendCoins_l2 ab
      (fun _ => |==> (allocaRes cliSpqrSendCoins_l2.allocas ab ∗ ⌜False⌝))
      (fun _ => |==> (allocaRes cliSpqrSendCoins_l2.allocas ab ∗ ⌜False⌝))
      (fun out _ => onExit out) 6
      [.int .w64 sretPtr, .int .w64 (ab 0 + 4704#64), .int .w64 vn0,
       .int .w64 (ab 0 + 4704#64), .int .w64 (ab 0 + 7968#64), .int .w64 (statesTagWord st)] := by
  have hsym4 : arm64V4Arch.symAddr (stuckEnvCtx pl m F K B callocStack) 4 =
      pl.atomAddr spqrSendCoinsJtAtom.id := by dsimp only [arm64V4Arch, stuckEnvCtx]; exact stuckSymAddr_4 pl
  have hsym5 : arm64V4Arch.symAddr (stuckEnvCtx pl m F K B callocStack) 5 =
      pl.atomAddr spqrSendCoinsAtom.id := by dsimp only [arm64V4Arch, stuckEnvCtx]; exact stuckSymAddr_5 pl
  have hlen_t16 : (bs920.take 16).length = 16 := by simp [hbs920]
  have hlen_m8 : ((bs920.drop 16).take 8).length = 8 := by simp [hbs920]
  have hlen_d24 : (bs920.drop 24).length = 896 := by simp [hbs920]
  have hsp2376 : ptsToUninit (ab 0 + 2376#64) 16 =
      (ptsToUninit (ab 0 + 2376#64) 8 ∗ ptsToUninit (ab 0 + 2384#64) 8) := by
    have h := AtomSep.ptsToUninit_add (addr := ab 0 + 2376#64) (m := 8) (n := 8) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
  have hsp2392 : ptsToUninit (ab 0 + 2392#64) 920 =
      (ptsToUninit (ab 0 + 2392#64) 16 ∗ ptsToUninit (ab 0 + 2408#64) 8 ∗ ptsToUninit (ab 0 + 2416#64) 896) := by
    have h1 := AtomSep.ptsToUninit_add (addr := ab 0 + 2392#64) (m := 16) (n := 904) (by decide)
    have h2 := AtomSep.ptsToUninit_add (addr := ab 0 + 2408#64) (m := 8) (n := 896) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2; rw [h1, h2]
  sep_rw [hsp2376]; sep_rw [hsp2392]
  prog_steps 12
  apply call_gpr1 (xs := [ab 0 + 2416#64, ab 0 + 4736#64, 896#64])
    (abi := memcpyUninitSpec .full (bs920.drop 24))
  · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
    apply frame_pure_pre ⟨by rw [hlen_d24]; rfl,
      hab_off 2416 896 (by decide), hab_off 4736 896 (by decide)⟩
    change _ ⊢ (ptsToUninit _ 896 ∗ ptsTo _ .full _) ∗ _
    sep_frame; exact Entails.rfl
  · dsimp only [stuckEnvCtx]; exact ⟨.full, bs920.drop 24, rfl⟩
  · rfl
  · intro r0
    dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
    have hrt16 : Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 (bs920.take 16)))) = bs920.take 16 := by
      simp only [List.drop_zero, List.take_of_length_le (by omega : (bs920.take 16).length ≤ 16)]
      exact ProofLib.V4.Val.encodeLE_decodeLE .w128 hlen_t16
    have hrt8 : Val.encodeLE .w64 (Val.decodeLE .w64 (List.take 8 (List.drop 0 ((bs920.drop 16).take 8)))) = (bs920.drop 16).take 8 := by
      simp only [List.drop_zero, List.take_of_length_le (by omega : ((bs920.drop 16).take 8).length ≤ 8)]
      exact ProofLib.V4.Val.encodeLE_decodeLE .w64 hlen_m8
    have hrejoin920 : (ptsTo (ab 0 + 2392#64) .full (bs920.take 16) ∗
        ptsTo (ab 0 + 2408#64) .full ((bs920.drop 16).take 8) ∗
        ptsTo (ab 0 + 2416#64) .full (bs920.drop 24)) = ptsTo (ab 0 + 2392#64) .full bs920 := by
      have h1 := AtomSep.ptsTo_append (addr := ab 0 + 2392#64) (dq := .full)
        (bs1 := bs920.take 16) (bs2 := bs920.drop 16) (by simp [hbs920])
      have h2 := AtomSep.ptsTo_append (addr := ab 0 + 2408#64) (dq := .full)
        (bs1 := (bs920.drop 16).take 8) (bs2 := bs920.drop 24) (by simp [hbs920])
      rw [show bs920.drop 24 = (bs920.drop 16).drop 8 by rw [List.drop_drop],
          List.take_append_drop] at h2
      rw [List.take_append_drop, hlen_t16,
          show ab 0 + 2392#64 + 16#64 = ab 0 + 2408#64 by simp only [BitVec.add_assoc]; rfl] at h1
      rw [hlen_m8, show ab 0 + 2408#64 + 8#64 = ab 0 + 2416#64 by simp only [BitVec.add_assoc]; rfl] at h2
      rw [List.drop_drop] at h2
      rw [← h2, ← h1]
    rcases hst_cases with ⟨s, rfl, hdiv_fs⟩ | ⟨s, rfl, hhdr_len, hdiv_ec⟩
    · -- KeysUnsampled (tag = 2, jt idx = 0) -> B7
      rw [show statesTagWord (.keysUnsampled s) = 2#64 from rfl]
      have hjt0 : ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ⊢
          ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded [0x00#8, 0x00#8] := by
        have hsub := ptsTo_discarded_subslice (pl.atomAddr spqrSendCoinsJtAtom.id)
          spqrSendCoinsJtAtom.bytes 0 2 (by rw [show spqrSendCoinsJtAtom.bytes.length = 64 by decide]; omega)
          (by rw [show spqrSendCoinsJtAtom.bytes.length = 64 by decide]; decide)
        have heq : (spqrSendCoinsJtAtom.bytes.drop 0).take 2 = [0x00#8, 0x00#8] := by decide +kernel
        rw [heq, BitVec.add_zero] at hsub; exact hsub
      sep_rw [hjt0]
      prog_steps_block
      rw [hsym4, hsym5, show (0#64 <<< 1 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
      prog_steps 1
      rw [show Val.decodeLE .w16 (List.take ProofLib.V4.MemW.w16.bytes (List.drop 0 [0x00#8, 0x00#8])) = .int .w16 0#16 from rfl]
      prog_pure_n 60
      simp only [hsym5]
      refine ProofLib.V4.Tactics.wpOps_assert_erased (A := arm64V4Arch) ?_ ?_
      · simp [ProofLib.V4.envGet]
      · prog_steps 2
        rw [hrt16, hrt8]; sep_rw [hrejoin920]
        sep_rw [hclose920 (ab 0 + 2392#64) (hab_off 2392 920 (by decide))]
        apply Entails.trans _ (b7_stuck_wp m F K B callocStack ab tp sretPtr nextPtr dqTape tape s bs920
          hab_off hbs920 hdiv_fs)
        swap; sep_frame; exact Entails.rfl
    · -- HeaderReceived (tag = 8, jt idx = 6) -> B23
      rw [show statesTagWord (.headerReceived s) = 8#64 from rfl]
      have hjt12 : ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ⊢
          ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id + 12#64) .discarded [0xeb#8, 0x00#8] := by
        have hsub := ptsTo_discarded_subslice (pl.atomAddr spqrSendCoinsJtAtom.id)
          spqrSendCoinsJtAtom.bytes 12 2 (by rw [show spqrSendCoinsJtAtom.bytes.length = 64 by decide]; omega)
          (by rw [show spqrSendCoinsJtAtom.bytes.length = 64 by decide]; decide)
        have heq : (spqrSendCoinsJtAtom.bytes.drop 12).take 2 = [0xeb#8, 0x00#8] := by decide +kernel
        rwa [heq] at hsub
      sep_rw [hjt12]
      prog_steps_block
      rw [hsym4, hsym5, show (6#64 <<< 1 : BitVec 64) = 12#64 from rfl]
      prog_steps 1
      rw [show Val.decodeLE .w16 (List.take ProofLib.V4.MemW.w16.bytes (List.drop 0 [0xeb#8, 0x00#8])) = .int .w16 235#16 from rfl]
      prog_pure_n 60
      simp only [hsym5]
      refine ProofLib.V4.Tactics.wpOps_assert_erased (A := arm64V4Arch) ?_ ?_
      · simp [ProofLib.V4.envGet, BitVec.add_assoc]
      · prog_steps 2
        rw [hrt16, hrt8]; sep_rw [hrejoin920]
        sep_rw [hclose920 (ab 0 + 2392#64) (hab_off 2392 920 (by decide))]
        apply Entails.trans _ (b23_stuck_wp m F K B callocStack ab tp sretPtr vn0 nextPtr dqTape tape
          pa2 sa2 s bs920 hab_off hbs920 hpa2 hsa2 hhdr_len hdiv_ec)
        swap; sep_frame; exact Entails.rfl

private theorem spqr_send_coins_stuck_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (callocStack : Nat) (ab : AllocaId → BitVec 64) (tp : BitVec 64)
    (sretPtr stateHdrPtr nextPtr : BitVec 64)
    (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8)) (pa0 sa0 : Nat)
    (_hsret_al : sretPtr.toNat % 8 = 0) (_hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hhdr_al : stateHdrPtr.toNat % 8 = 0) (hhdr_bnd : stateHdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hlen : stateBs.length ≤ 300000) (htight : TopStateTight F K stateBs)
    (hdiv : ¬ SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hpa : B.decodeStatePhys stateBs.length + B.statesFromPbPhys + headerReceivedStuckPhys ≤ pa0)
    (hsa : B.decodeStateSlots stateBs.length + B.statesFromPbSlots + headerReceivedStuckSlots ≤ sa0)
    (hab_al : (ab 0).toNat % 16 = 0) :
    (allocaRes cliSpqrSendCoins_l2.allocas ab ∗
     ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗
     ptsToUninit sretPtr 0x48 ∗
     RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
     CoinsState pl dqTape nextPtr tape ∗ m.Heap pa0 sa0 ∗ StuckCont onExit pl) ⊢
    wpFnTerm arm64V4Arch .erased (stuckEnvCtx pl m F K B callocStack) { tlsBase := tp }
      cliSpqrSendCoins_l2 ab
      (fun _ => |==> (allocaRes cliSpqrSendCoins_l2.allocas ab ∗ ⌜False⌝))
      (fun _ => |==> (allocaRes cliSpqrSendCoins_l2.allocas ab ∗ ⌜False⌝))
      (fun out _ => onExit out) [.int .w64 sretPtr, .int .w64 stateHdrPtr] := by
  obtain ⟨stPb, v1Pb, hdec, hinner, hcases⟩ := spqrSend_not_terminates_cases hdiv
  have hex_tight : ∃ st0, BOkTight (F := F) st0 ∧ v1Pb = st0.into_pb :=
    topStateTight_v1Pb_exists_tight htight hdec hinner
  change ((⌜(ab 0).toNat + 0x1f20 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 0x1f20 ∗ emp) ∗ _) ⊢ _
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hab_bnd => ?_
  have hab_off : ∀ (off n : Nat), off + n ≤ 0x1f20 → (ab 0 + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 := by
    intro off n hle; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hab_al8 : ∀ (off : Nat), off % 8 = 0 → off < 0x1f20 → (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
    intro off h8 hlt; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  prog_enter
  prog_steps
  -- B0: call sym=0 (spqr::decode_state), sret = ab 0 + 0x1260 (352 bytes)
  rw [show BitVec.ofNat 64 (3872 + 8) = 0xf28#64 from rfl]
  prog_alloca_split (ab 0 + 0xf28#64) into [824, 352, 2912]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  apply call_sret (xs := [stateHdrPtr]) (x8 := ab 0 + 0x1260#64)
    (abi := spqrDecodeStateSpec m.Heap m.Block stateHdrPtr (ab 0 + 0x1260#64) dqState stateBs pa0 sa0
      (B.decodeStatePhys stateBs.length) (B.decodeStateSlots stateBs.length) B.decodeStateStack)
  · dsimp only [spqrDecodeStateSpec, regsOfGpr, listAt]
    apply frame_pure_pre ⟨rfl, rfl, hhdr_bnd, hhdr_al,
      hab_off 0x1260 352 (by decide), hab_al8 0x1260 (by decide) (by decide),
      by omega, by omega, by omega⟩
    change _ ⊢ (ptsToUninit _ 352 ∗ RustVecU8Own _ _ _ _ ∗ _) ∗ _
    sep_frame; exact Entails.rfl
  · dsimp only [stuckEnvCtx]; exact ⟨stateHdrPtr, ab 0 + 0x1260#64, dqState, stateBs, pa0, sa0, hlen, htight, rfl⟩
  · rfl
  · dsimp only [spqrDecodeStateSpec, regsOfGpr, listAt]
    rw [hdec]; dsimp only [PqRatchetStateResultOwn, PqRatchetStatePBOwn]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun pa1 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun sa1 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa1, hsa1⟩ => ?_
    rw [sepConj_assoc, sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
    -- Split [ab 0 + 8 .. ab 0 + 0xf20) around [0x190..0x1a8) for B0 stores
    prog_alloca_split (ab 0 + 8#64) into [392, 16, 8, 3448]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- Open versionNegotiation (at +0x1260, 48B)
    rw [sepConj_assoc]
    refine Entails.trans (sepConj_mono (optVnOwn_to_split m.Block (ab 0 + 0x1260#64) stPb.versionNegotiation
      (hab_off 0x1260 48 (by decide))) Entails.rfl) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun vn0 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun vn16 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun vn24 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun vn40 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hvn0_ne, hvn16, hvn24, hvn40⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps
    prog_branch
    · -- B2: memcpy 320B from (ab 0 + 0x1280) to (ab 0 + 0x50)
      prog_steps
      have hRel320 : SpqrSendReloc.Relocatable (16 + (80 + 224)) (fun p =>
          ptsTo p .full vn40 ∗
            (OptChainPBOwn m.Block (p + 16#64) .full stPb.chain ∗
              OptPqRatchetInnerPBOwn m.Block ((p + 16#64) + 80#64) .full stPb.inner)) :=
        (relocatable_ptsTo vn40 hvn40).seq
          ((SpqrSendReloc.relocatable_optChainPBOwn m.Block stPb.chain).seq
            (relocatable_optPqRatchetInnerPBOwn m.Block stPb.inner))
      apply Entails.trans (by
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl : _ ⊢
        (ptsTo (ab 0 + 4736#64) .full vn40 ∗
          (OptChainPBOwn m.Block (ab 0 + 4736#64 + 16#64) .full stPb.chain ∗
            OptPqRatchetInnerPBOwn m.Block ((ab 0 + 4736#64 + 16#64) + 80#64) .full stPb.inner)) ∗ _)
      refine wp_reloc_open hRel320 (hab_off 4736 320 (by decide)) fun bs320 H320 hbs320 hclose320 => ?_
      -- Split [ab 0 + 8 .. ab 0 + 400) around [48..80) and [80..400) (320B)
      prog_alloca_split (ab 0 + 8#64) into [40, 8, 16, 8, 320]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      apply call_gpr1 (xs := [ab 0 + 80#64, ab 0 + 4736#64, 320#64])
        (abi := memcpyUninitSpec .full bs320)
      · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
        apply frame_pure_pre ⟨by rw [hbs320]; rfl,
          hab_off 80 320 (by decide), hab_off 4736 320 (by decide)⟩
        change _ ⊢ (ptsToUninit _ 320 ∗ ptsTo _ .full _) ∗ _
        sep_frame; exact Entails.rfl
      · dsimp only [stuckEnvCtx]; exact ⟨.full, bs320, rfl⟩
      · rfl
      · intro r0
        dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
        sep_rw [hclose320 (ab 0 + 80#64) (hab_off 80 (16 + (80 + 224)) (by decide))]
        rw [show ab 0 + 80#64 + 16#64 = ab 0 + 96#64 by simp only [BitVec.add_assoc]; rfl,
            show ab 0 + 96#64 + 80#64 = ab 0 + 176#64 by simp only [BitVec.add_assoc]; rfl]
        rw [hinner]; dsimp only [OptPqRatchetInnerPBOwn]
        -- Peek head of V1StatePBOwn at ab 0 + 176 (0xb0)
        sep_rw [v1StatePBOwn_peek_head m.Block (ab 0 + 176#64) v1Pb]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun wInner => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun RInner => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hw_ne3, hRecloseInner⟩ => ?_
        have hvn16_rt : Val.encodeLE .w128 (Val.decodeLE .w128 (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 vn16))) = vn16 := by
          simp only [List.drop_zero, ProofLib.V4.MemW.bytes, List.take_of_length_le (by omega : vn16.length ≤ 16)]
          exact ProofLib.V4.Val.encodeLE_decodeLE .w128 hvn16
        have hvn24_rt : Val.encodeLE .w64 (Val.decodeLE .w64 (List.take ProofLib.V4.MemW.w64.bytes (List.drop 0 vn24))) = vn24 := by
          simp only [List.drop_zero, ProofLib.V4.MemW.bytes, List.take_of_length_le (by omega : vn24.length ≤ 8)]
          exact ProofLib.V4.Val.encodeLE_decodeLE .w64 hvn24
        rw [hvn16_rt, hvn24_rt]
        prog_steps 16
        split
        · -- B5: states_from_pb(x0 = ab 0 + 176, x8 = ab 0 + 0x1260)
          sep_rw [hRecloseInner]
          prog_steps 15
          -- Recombine [0x1260..0x1600) (928B = 0x3a0) for states_from_pb sret via bupdAbi
          prog_alloca_split (ab 0 + 5056#64) into [576, 2336]
          apply call_sret_bupd (xs := [ab 0 + 176#64]) (x8 := ab 0 + 4704#64)
            (Pre1 := ptsToU64 (ab 0 + 4704#64) .full vn0 ∗ ptsTo (ab 0 + 4712#64) .full vn16 ∗
              ptsTo (ab 0 + 4728#64) .full vn24 ∗ ptsTo (ab 0 + 4736#64) .full bs320 ∗
              ptsToUninit (ab 0 + 5056#64) 576 ∗
              V1StatePBOwn m.Block (ab 0 + 176#64) .full v1Pb ∗ m.Heap pa1 sa1)
            (abi := statesFromPbSpec F m.Heap m.Block (ab 0 + 176#64) (ab 0 + 4704#64) v1Pb pa1 sa1
              B.statesFromPbPhys B.statesFromPbSlots B.statesFromPbStack)
          · sep_frame; exact Entails.rfl
          · have h1 : ptsToU64 (ab 0 + 4704#64) .full vn0 ⊢ |==> ptsToUninit (ab 0 + 4704#64) 8 := by
              have := AtomSep.ptsTo_uninit_of_full (ab 0 + 4704#64) (leBytes64 vn0)
              rwa [show (leBytes64 vn0).length = 8 from by simp [leBytes64]] at this
            have h2 : ptsTo (ab 0 + 4712#64) .full vn16 ⊢ |==> ptsToUninit (ab 0 + 4712#64) 16 := by
              have := AtomSep.ptsTo_uninit_of_full (ab 0 + 4712#64) vn16; rwa [hvn16] at this
            have h3 : ptsTo (ab 0 + 4728#64) .full vn24 ⊢ |==> ptsToUninit (ab 0 + 4728#64) 8 := by
              have := AtomSep.ptsTo_uninit_of_full (ab 0 + 4728#64) vn24; rwa [hvn24] at this
            have h4 : ptsTo (ab 0 + 4736#64) .full bs320 ⊢ |==> ptsToUninit (ab 0 + 4736#64) 320 := by
              have := AtomSep.ptsTo_uninit_of_full (ab 0 + 4736#64) bs320; rwa [hbs320] at this
            sep_rw [h1]; sep_rw [h2]; sep_rw [h3]; sep_rw [h4]
            sep_rw [AtomSep.ptsToUninit_coalesce_entails (addr1 := ab 0 + 4736#64) (addr2 := ab 0 + 5056#64) (m := 320) (n := 576) (by simp only [BitVec.add_assoc]; rfl)]
            sep_rw [AtomSep.ptsToUninit_coalesce_entails (addr1 := ab 0 + 4728#64) (addr2 := ab 0 + 4736#64) (m := 8) (n := 896) (by simp only [BitVec.add_assoc]; rfl)]
            sep_rw [AtomSep.ptsToUninit_coalesce_entails (addr1 := ab 0 + 4712#64) (addr2 := ab 0 + 4728#64) (m := 16) (n := 904) (by simp only [BitVec.add_assoc]; rfl)]
            sep_rw [AtomSep.ptsToUninit_coalesce_entails (addr1 := ab 0 + 4704#64) (addr2 := ab 0 + 4712#64) (m := 8) (n := 920) (by simp only [BitVec.add_assoc]; rfl)]
            dsimp only [statesFromPbSpec, regsOfGpr, listAt]
            exact Entails.trans (pure_sepConj_intro_left ⟨rfl, rfl, hab_off 176 224 (by decide),
              hab_al8 176 (by decide) (by decide), hab_off 4704 928 (by decide),
              hab_al8 4704 (by decide) (by decide), by omega, by omega⟩ (by sep_perm)) (bupd_intro _)
          · dsimp only [stuckEnvCtx]; exact ⟨ab 0 + 176#64, ab 0 + 4704#64, v1Pb, pa1, sa1, hex_tight, rfl⟩
          · rfl
          · dsimp only [statesFromPbSpec, regsOfGpr, listAt]
            rw [sepExists_sepConj_left]; refine sepExists_elim fun pa2 => ?_
            rw [sepExists_sepConj_left]; refine sepExists_elim fun sa2 => ?_
            rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa2, hsa2⟩ => ?_
            have hpa2_hr : headerReceivedStuckPhys ≤ pa2 := by omega
            have hsa2_hr : headerReceivedStuckSlots ≤ sa2 := by omega
            have hst_ex : ∃ st, States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok st ∧
                statesTagWord st + 1#64 ≠ 0#64 ∧
                ((∃ s, st = .keysUnsampled s ∧
                  ¬ Mlkem768FromSeedTerminates ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩) ∨
                 (∃ s, st = .headerReceived s ∧ s.uc.hdr.length = 64 ∧ ¬ Mlkem768Encaps1Terminates s.uc.hdr)) := by
              rcases hcases with ⟨s, h1, h2⟩ | ⟨s, h1, h2, h3⟩
              · exact ⟨.keysUnsampled s, h1, by simp [statesTagWord], Or.inl ⟨s, rfl, h2⟩⟩
              · exact ⟨.headerReceived s, h1, by simp [statesTagWord], Or.inr ⟨s, rfl, h2, h3⟩⟩
            obtain ⟨st, hfpb, htag_ne, hst_cases⟩ := hst_ex
            rw [hfpb]
            dsimp only [StatesResultOwn]
            -- Split [ab 0 + 424 .. ab 0 + 3872) (3448B) around [2352..2376) (B5 error copy) and [2392..3312) (B6 memcpy)
            have hsp424 : ptsToUninit (ab 0 + 424#64) 3448 =
                (ptsToUninit (ab 0 + 424#64) 1928 ∗ ptsToUninit (ab 0 + 2352#64) 16 ∗
                 ptsToUninit (ab 0 + 2368#64) 8 ∗ ptsToUninit (ab 0 + 2376#64) 16 ∗
                 ptsToUninit (ab 0 + 2392#64) 920 ∗ ptsToUninit (ab 0 + 3312#64) 560) := by
              have h := uninit_split6 (ab 0 + 424#64) (n1 := 1928) (n2 := 16) (n3 := 8) (n4 := 16) (n5 := 920) (n6 := 560) (by decide)
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
              exact h
            sep_rw [hsp424]
            sep_rw [(SpqrSendRelocStates.statesOwn_iff_tag_and_body m.Block (ab 0 + 4704#64) .full st (hab_off 4704 928 (by decide))).1]
            rw [show ab 0 + 4704#64 + 8#64 = ab 0 + 4712#64 by simp only [BitVec.add_assoc]; rfl]
            sep_rw [relocatable_statesBodyOwn (F := F) m.Block st (ab 0 + 4712#64) (hab_off 4712 920 (by decide))]
            rw [sepExists_sepConj_left]; refine sepExists_elim fun bs920 => ?_
            rw [sepExists_sepConj_left]; refine sepExists_elim fun H920 => ?_
            rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs920, hclose920⟩ => ?_
            have hbs920_sp : ptsTo (ab 0 + 4712#64) .full bs920 =
                (ptsTo (ab 0 + 4712#64) .full (bs920.take 16) ∗
                 ptsTo (ab 0 + 4728#64) .full ((bs920.drop 16).take 8) ∗
                 ptsTo (ab 0 + 4736#64) .full (bs920.drop 24)) := by
              have h1 := AtomSep.ptsTo_append (addr := ab 0 + 4712#64) (dq := .full)
                (bs1 := bs920.take 16) (bs2 := bs920.drop 16) (by simp [hbs920])
              have h2 := AtomSep.ptsTo_append (addr := ab 0 + 4728#64) (dq := .full)
                (bs1 := (bs920.drop 16).take 8) (bs2 := bs920.drop 24) (by simp [hbs920])
              rw [show bs920.drop 24 = (bs920.drop 16).drop 8 by rw [List.drop_drop],
                  List.take_append_drop] at h2
              rw [List.take_append_drop, show (bs920.take 16).length = 16 by simp [hbs920],
                  show ab 0 + 4712#64 + 16#64 = ab 0 + 4728#64 by simp only [BitVec.add_assoc]; rfl] at h1
              rw [show ((bs920.drop 16).take 8).length = 8 by simp [hbs920],
                  show ab 0 + 4728#64 + 8#64 = ab 0 + 4736#64 by simp only [BitVec.add_assoc]; rfl,
                  List.drop_drop] at h2
              rw [h1, h2]
            sep_rw [hbs920_sp]
            have hlen_t16 : (bs920.take 16).length = 16 := by simp [hbs920]
            have hlen_m8 : ((bs920.drop 16).take 8).length = 8 := by simp [hbs920]
            prog_steps 18
            split
            · rename_i hbr; exfalso; simp only [beq_iff_eq] at hbr; exact htag_ne hbr
            · have hrt16 : Val.encodeLE .w128 (Val.decodeLE .w128 (List.take ProofLib.V4.MemW.w128.bytes (List.drop 0 (bs920.take 16)))) = bs920.take 16 := by
                simp only [List.drop_zero, ProofLib.V4.MemW.bytes, List.take_of_length_le (by omega : (bs920.take 16).length ≤ 16)]
                exact ProofLib.V4.Val.encodeLE_decodeLE .w128 hlen_t16
              have hrt8 : Val.encodeLE .w64 (Val.decodeLE .w64 (List.take ProofLib.V4.MemW.w64.bytes (List.drop 0 ((bs920.drop 16).take 8)))) = (bs920.drop 16).take 8 := by
                simp only [List.drop_zero, ProofLib.V4.MemW.bytes, List.take_of_length_le (by omega : ((bs920.drop 16).take 8).length ≤ 8)]
                exact ProofLib.V4.Val.encodeLE_decodeLE .w64 hlen_m8
              rw [hrt16, hrt8, show ab 0 + 5056#64 + 576#64 = ab 0 + 5632#64 by simp only [BitVec.add_assoc]; rfl]
              apply Entails.trans _ (b6_stuck_wp m F K B callocStack ab tp sretPtr vn0 nextPtr dqTape tape
                pa2 sa2 st bs920 H920 hab_off hbs920 hclose920 hpa2_hr hsa2_hr hst_cases)
              swap; sep_frame; exact Entails.rfl
        · rename_i hbr; exfalso
          simp only [bne_iff_ne, ne_eq, not_not] at hbr
          exact hw_ne3 (by rw [← BitVec.add_zero wInner, show (0#64 : BitVec 64) = 3#64 + nicheMinus3Word from rfl, ← BitVec.add_assoc, hbr, BitVec.zero_add])
    · rename_i hbr; exfalso
      simp only [bne_iff_ne, ne_eq, not_not] at hbr
      exact hvn0_ne (by rw [← BitVec.add_zero vn0, show (0#64 : BitVec 64) = 2#64 + nicheMinus2Word from rfl, ← BitVec.add_assoc, hbr, BitVec.zero_add])

/-- `spqr::send::<Coins>` (`spqrSendCoinsAtom`) reaches `SampleNttStuckPost pl` whenever
`¬ SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape)`. -/
theorem spqr_send_coins_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    {smBuild : SignalMessageBuilder} {allowOtr : Prop} {mkgGen : MkgGenerator} {allowMlKem : Prop}
    (callocStack hookStack : Nat) (abortPre : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B smBuild allowOtr mkgGen allowMlKem)
    (pdeps : CliSpqrSendPanicExtDeps onExit pl ctx m F B callocStack hookStack abortPre allowOtr allowMlKem)
    (hmlkem : allowMlKem)
    (rb : MachineRegs) (sretPtr stateHdrPtr nextPtr : BitVec 64)
    (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8)) (pa0 sa0 cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : 0x1f80 + Nat.max (Nat.max B.decodeStateStack B.statesFromPbStack)
      (Nat.max (Nat.max 80 callocStack) (Nat.max B.mlkemFromSeedStack B.mlkemEncaps1Stack)) ≤ cap)
    (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = stateHdrPtr)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hhdr_al : stateHdrPtr.toNat % 8 = 0) (hhdr_bnd : stateHdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hlen : stateBs.length ≤ 300000) (htight : TopStateTight F K stateBs)
    (hdiv : ¬ SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape))
    (hpa : B.decodeStatePhys stateBs.length + B.statesFromPbPhys + headerReceivedStuckPhys ≤ pa0)
    (hsa : B.decodeStateSlots stateBs.length + B.statesFromPbSlots + headerReceivedStuckSlots ≤ sa0) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x48 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape nextPtr tape ∗ m.Heap pa0 sa0)
      (SampleNttStuckPost pl) := by
  let calleeStack := Nat.max (Nat.max B.decodeStateStack B.statesFromPbStack)
    (Nat.max (Nat.max 80 callocStack) (Nat.max B.mlkemFromSeedStack B.mlkemEncaps1Stack))
  have hsn1 : B.decodeStateStack ≤ calleeStack := by dsimp [calleeStack]; simp only [Nat.max_eq_max]; omega
  have hsn2 : B.statesFromPbStack ≤ calleeStack := by dsimp [calleeStack]; simp only [Nat.max_eq_max]; omega
  have hsn3 : 80 ≤ calleeStack := by dsimp [calleeStack]; simp only [Nat.max_eq_max]; omega
  have hsn4 : Nat.max 48 callocStack ≤ calleeStack := by dsimp [calleeStack]; simp only [Nat.max_eq_max]; omega
  have hsn_fs : B.mlkemFromSeedStack ≤ calleeStack := by dsimp [calleeStack]; simp only [Nat.max_eq_max]; omega
  have hsn_ec : B.mlkemEncaps1Stack ≤ calleeStack := by dsimp [calleeStack]; simp only [Nat.max_eq_max]; omega
  have hLower := stuck_lowerSound m F K B callocStack hookStack calleeStack abortPre
    hpl hctx hrt_ctx deps pdeps hmlkem hsn1 hsn2 hsn3 hsn4 hsn_fs hsn_ec
  obtain ⟨ab, hLay, hReach⟩ := hLower 0#64 rb cap (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) hsp hcap
  have hab_al : (ab 0).toNat % 16 = 0 := by
    rcases hLay with ⟨sp0, hAl, rfl⟩
    have h0 : ProofLib.Arm64.V4.frameChunksAb sp0 cliSpqrSendCoins_hints.frameSize
        cliSpqrSendCoins_hints.chunks 0 = sp0 - 0x1f80#64 := by
      change sp0 + BitVec.ofInt 64 (-8064) = sp0 - 0x1f80#64
      rw [BitVec.sub_eq_add_neg]; rfl
    rw [h0, BitVec.toNat_sub]
    change (2 ^ 64 - 8064 + sp0.toNat) % 2 ^ 64 % 16 = 0
    omega
  have hRead : readCallConvArgs cliSpqrSendCoins_cc rb = [.int .w64 sretPtr, .int .w64 stateHdrPtr] := by
    rw [← hx0, ← hx1]; rfl
  rw [hRead] at hReach
  have hWp := spqr_send_coins_stuck_wp m F K B callocStack ab 0#64 sretPtr stateHdrPtr nextPtr
    dqState dqTape stateBs tape pa0 sa0 hsret_al hsret_bnd hhdr_al hhdr_bnd hlen htight hdiv hpa hsa hab_al
  have hjt : ctx ⊢ ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes :=
    Entails.trans (ctx_send_jt hctx)
      (AtomSep.ObjLink.roDataAtomLoaded_noRelocs (atom := spqrSendCoinsJtAtom) (pl := pl) rfl rfl)
  have hReachFalse : Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id)
      ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x48 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape nextPtr tape ∗ m.Heap pa0 sa0) ∗ StuckCont onExit pl)
      (fun _ => ⌜False⌝) := by
    refine Reaches.mono_post (fun pc' => ?_) (Reaches.mono_pre ?_ hReach)
    · refine pure_sepConj_elim_left fun _ => sepExists_elim fun rb' =>
        pure_sepConj_elim_left fun _ =>
          Entails.trans (by sep_perm : _ ⊢ (⌜False⌝ ∨ₛ ⌜False⌝) ∗ (regsOwn rb' ∗ StackBelow rb.sp cap))
            (Entails.trans (Entails.of_eq (AtomSep.sepOr_sepConj_left _ _ _))
              (AtomSep.sepOr_elim (pure_sepConj_elim_left False.elim) (pure_sepConj_elim_left False.elim)))
    · have hWand :
          (ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗
           ptsToUninit sretPtr 0x48 ∗ RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
           CoinsState pl dqTape nextPtr tape ∗ m.Heap pa0 sa0 ∗ StuckCont onExit pl) ⊢
          (allocaRes cliSpqrSendCoins_l2.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTerm arm64V4Arch .erased (stuckEnvCtx pl m F K B callocStack) { tlsBase := 0#64 }
                cliSpqrSendCoins_l2 ab
                (fun _ => |==> (allocaRes cliSpqrSendCoins_l2.allocas ab ∗ ⌜False⌝))
                (fun _ => |==> (allocaRes cliSpqrSendCoins_l2.allocas ab ∗ ⌜False⌝))
                (fun out _ => onExit out) [.int .w64 sretPtr, .int .w64 stateHdrPtr])) :=
        AtomSep.sepImp_intro (Entails.trans (by sep_perm)
          (Entails.trans hWp (uninitBupd_intro arm64V4Arch.logic _)))
      have h1 : ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x48 ∗
          RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
          CoinsState pl dqTape nextPtr tape ∗ m.Heap pa0 sa0) ∗ StuckCont onExit pl) ⊢
          ((ctx ∗ ctx) ∗ (regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x48 ∗
            RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
            CoinsState pl dqTape nextPtr tape ∗ m.Heap pa0 sa0 ∗ StuckCont onExit pl)) :=
        Entails.trans (by sep_perm) (sepConj_mono (Entails.of_eq (pers_dup (P := ctx))) Entails.rfl)
      have h2 : ((ctx ∗ ctx) ∗ (regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x48 ∗
          RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
          CoinsState pl dqTape nextPtr tape ∗ m.Heap pa0 sa0 ∗ StuckCont onExit pl)) ⊢
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            (ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗
             ptsToUninit sretPtr 0x48 ∗ RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
             CoinsState pl dqTape nextPtr tape ∗ m.Heap pa0 sa0 ∗ StuckCont onExit pl)) :=
        Entails.trans (sepConj_mono (sepConj_mono Entails.rfl hjt) Entails.rfl) (by sep_perm)
      exact Entails.trans h1 (Entails.trans h2
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hWand))))
  exact reaches_of_false_with_cont hReachFalse

end LibsignalBinary.Proofs.Cli.SpqrSend1a
