/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit3 -- proof-setup: allow-public-import
import ProofLib.Core.V5
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.MainRunReloc
import LibsignalBinary.Proofs.Cli.MainRun1b
import LibsignalBinary.Proofs.Cli.MainRunEpilogue
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.MainRunInit2
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `libsignal_cli::run` — `Call::Init` Stage B (`B228 → B253`)

Proves Stage B of `Call::Init` in ProofLib V5 (`wpBlockTerm` on `cliRunFnSplit`):
1. `B228`: `PublicKey::deserialize` on `spkKeyRaw` (`sym = 47`, `cc = 2`); errors unwind via
   `B229 → B230/B241 → B231/B247/B242 → B249 → finish_b292_ok`.
2. `B232 → B233 → B234`: packs `spkPk` into `ab 0 + 240..272` + `x27`, allocates 64 B for
   `spkSig` via `RawVecInner::try_allocate_in` (`sym = 70`, `cc = 1`), and copies `spkSig` via
   `memcpy` (`sym = 43`, `cc = 8`).
3. `B235`: `kem::Key<Public>::deserialize` on `kpkKeyRaw` (`sym = 71`, `cc = 8`); errors free
   `spkSigBuf` in `B243 → B244 → B251` and unwind via `finish_b292_ok`.
4. `B236 → B237 → B238 → B239 → (B240 | B252) → B253`: allocates & copies `kpkSig` (64 B),
   relocates `OpkHold` into `OpkStageBHold` when non-empty, and enters Stage C at `B253`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunInit4

open Arm64
open Arm64.Process (ProcessOutcome)
open ProofLib.V4 (AllocaId Val W Op Term wpOps)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit ptsTo_append ptsToUninit_add fsTreeOwn bupd_mono sepConj_mono sepConj_mono_left
  sepConj_mono_right pure_sepConj_intro_left sepExists_intro sepConj_assoc)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SignalProtocolError)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.LinkBase (CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_parse
  cliAllLoadedCtx_to_storesDrop)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ResultNeg2Own RustBoxSliceOwn PublicKeyAt
  resultOkNeg2Word speTagBaseWord)
open LibsignalBinary.Proofs.Cli.ParseDefs (ofLe32 splitSigned kemPublicKeyDecode)
open LibsignalBinary.Proofs.Cli.ParseAlloc (cliTryAllocateInAtom cliTryAllocateInFreshSpec
  cli_try_allocate_in_fresh_atom_ok)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropPlacement CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn CliRunResultOwn StoresState StoresOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (CurvePubKeyResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (publicKeyDeserializeSpec)
open LibsignalBinary.Proofs.Cli.MainRunDefs (CliMainRunLeafDeps VecU8Tail
  kemPublicKeyDeserializeSpec speOwn_to_any)
open LibsignalBinary.Proofs.Cli.MainRunReloc (SpeDetached6 speAnyOwn_detach6)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RawHeapBuf bupd_vecTail_to_raw)
open LibsignalBinary.Proofs.Cli.MainRun1a (runSymAddr runWpBlock runWpOps RunAbOk
  runRegsOfGprs runRegsOfSret run_wp_abi_0 run_wp_abi_1 run_wp_abi_sret)
open LibsignalBinary.Proofs.Cli.MainRun1b (sepExists_l pure_l bupd_elim_l bupd_merge
  bupd_forget_u64 bupd_forget_u32 bupd_forget_bytes
  elimBupd_runWpBlock_of_head_ok)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue (run_call_dealloc run_call_memcpy)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (hrm_to_memcpy bupd_forget_u64_2 bupd_forget_u64_3
  pack_spe_copy_detached6 SroaSpeV5)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (splitSigned_eq InitFrame2Gap finish_b292_ok)
open LibsignalBinary.Proofs.Cli.MainRunInit3 (OpkHold bupd_forget_opkHold InitFrame3Gap
  merge_init_frame3_to_2 sroaSpeV5_exists_any)
open scoped LibsignalBinary.Proofs.Common.FastSep

/-! ## 1. `OpkStageBHold`, `InitFrame4Gap`, & Local Helpers -/

/-- Relocated OPK hold at `B253` entry (`224..240`, `284..288`, `768..774`, `800..809`, `896..903`). -/
@[expose] def OpkStageBHold (spF : BitVec 64) (optId : Option (BitVec 32))
    (optPk : Option PublicKey) : SepProp :=
  match optId, optPk with
  | none, none =>
    ptsToUninit (spF + 224#64) 16 ∗ ptsToUninit (spF + 284#64) 4 ∗
    ptsToUninit (spF + 768#64) 6 ∗ ptsToUninit (spF + 800#64) 9 ∗ ptsToUninit (spF + 896#64) 7
  | some opkId, some opkPk =>
    ∃ₛ (b0 b1 b2 b3 b4 b5 b6 b7 b8 : BitVec 8) (w9 : BitVec 32) (h13 : BitVec 16)
        (q15 q23 : BitVec 64) (b31 : BitVec 8),
      ⌜opkPk.bytes.toList = [b0, b1, b2, b3, b4, b5, b6] ++ [b7] ++ [b8] ++
          leBytes32 w9 ++ leBytes16 h13 ++ leBytes64 q15 ++ leBytes64 q23 ++ [b31]⌝ ∗
      ptsToU32 (spF + 224#64) .full (b8.zeroExtend 32) ∗
      ptsToU32 (spF + 228#64) .full (b7.zeroExtend 32) ∗
      ptsToU64 (spF + 232#64) .full q15 ∗
      ptsToU32 (spF + 284#64) .full opkId ∗
      ptsToU32 (spF + 768#64) .full w9 ∗
      ptsToU16 (spF + 772#64) .full h13 ∗
      ptsToU64 (spF + 800#64) .full q23 ∗
      ptsToU8 (spF + 808#64) .full b31 ∗
      ptsTo (spF + 896#64) .full [b0, b1, b2, b3, b4, b5, b6]
  | _, _ => ⌜False⌝

/-- Remaining uninitialized stack intervals of the `10736`-byte frame at `B253` entry
(after carving `240..272`, `768..774`, `800..809`, `896..903` and restoring `544..553`, `952..959`,
`984..990` from `InitFrame3Gap`). -/
@[expose] def InitFrame4Gap (spF : BitVec 64) : SepProp :=
  ptsToUninit spF 224 ∗ ptsToUninit (spF + 480#64) 128 ∗
  ptsToUninit (spF + 624#64) 48 ∗
  ptsToUninit (spF + 704#64) 64 ∗ ptsToUninit (spF + 774#64) 26 ∗
  ptsToUninit (spF + 809#64) 87 ∗ ptsToUninit (spF + 903#64) 329 ∗
  ptsToUninit (spF + 1280#64) 4688 ∗ ptsToUninit (spF + 6016#64) 3120 ∗
  ptsToUninit (spF + 9184#64) 1552

private theorem carve_704_for_stageB (spF : BitVec 64) :
    ptsToUninit (spF + 704#64) 248 ⊢
      ptsToUninit (spF + 704#64) 64 ∗ ptsToUninit (spF + 768#64) 6 ∗
      ptsToUninit (spF + 774#64) 26 ∗ ptsToUninit (spF + 800#64) 9 ∗
      ptsToUninit (spF + 809#64) 87 ∗ ptsToUninit (spF + 896#64) 7 ∗
      ptsToUninit (spF + 903#64) 49 := by
  have h : ptsToUninit (spF + 704#64) 248 =
      ptsToUninit (spF + 704#64) 64 ∗ ptsToUninit (spF + 768#64) 6 ∗
      ptsToUninit (spF + 774#64) 26 ∗ ptsToUninit (spF + 800#64) 9 ∗
      ptsToUninit (spF + 809#64) 87 ∗ ptsToUninit (spF + 896#64) 7 ∗
      ptsToUninit (spF + 903#64) 49 := by
    rw [ptsToUninit_add (addr := spF + 704#64) (m := 64) (n := 184) (by decide),
        ptsToUninit_add (addr := (spF + 704#64) + 64#64) (m := 6) (n := 178) (by decide),
        ptsToUninit_add (addr := ((spF + 704#64) + 64#64) + 6#64) (m := 26) (n := 152) (by decide),
        ptsToUninit_add (addr := (((spF + 704#64) + 64#64) + 6#64) + 26#64) (m := 9) (n := 143) (by decide),
        ptsToUninit_add (addr := ((((spF + 704#64) + 64#64) + 6#64) + 26#64) + 9#64) (m := 87) (n := 56) (by decide),
        ptsToUninit_add (addr := (((((spF + 704#64) + 64#64) + 6#64) + 26#64) + 9#64) + 87#64) (m := 7) (n := 49) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.of_eq h

private theorem merge_frame4_gap (spF : BitVec 64) :
    (ptsToUninit spF 224 ∗
      ptsToUninit (spF + 480#64) 64 ∗ ptsToUninit (spF + 544#64) 9 ∗ ptsToUninit (spF + 553#64) 55 ∗
      ptsToUninit (spF + 624#64) 48 ∗
      ptsToUninit (spF + 704#64) 64 ∗ ptsToUninit (spF + 774#64) 26 ∗ ptsToUninit (spF + 809#64) 87 ∗
      ptsToUninit (spF + 903#64) 49 ∗ ptsToUninit (spF + 952#64) 7 ∗ ptsToUninit (spF + 959#64) 25 ∗
      ptsToUninit (spF + 984#64) 6 ∗ ptsToUninit (spF + 990#64) 242 ∗
      ptsToUninit (spF + 1280#64) 4688 ∗ ptsToUninit (spF + 6016#64) 3120 ∗
      ptsToUninit (spF + 9184#64) 1552) ⊢ InitFrame4Gap spF := by
  unfold InitFrame4Gap
  have h480 : ptsToUninit (spF + 480#64) 128 =
      ptsToUninit (spF + 480#64) 64 ∗ ptsToUninit (spF + 544#64) 9 ∗ ptsToUninit (spF + 553#64) 55 := by
    rw [ptsToUninit_add (addr := spF + 480#64) (m := 64) (n := 64) (by decide),
        ptsToUninit_add (addr := (spF + 480#64) + 64#64) (m := 9) (n := 55) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h903 : ptsToUninit (spF + 903#64) 329 =
      ptsToUninit (spF + 903#64) 49 ∗ ptsToUninit (spF + 952#64) 7 ∗
      ptsToUninit (spF + 959#64) 25 ∗ ptsToUninit (spF + 984#64) 6 ∗ ptsToUninit (spF + 990#64) 242 := by
    rw [ptsToUninit_add (addr := spF + 903#64) (m := 49) (n := 280) (by decide),
        ptsToUninit_add (addr := (spF + 903#64) + 49#64) (m := 7) (n := 273) (by decide),
        ptsToUninit_add (addr := ((spF + 903#64) + 49#64) + 7#64) (m := 25) (n := 248) (by decide),
        ptsToUninit_add (addr := (((spF + 903#64) + 49#64) + 7#64) + 25#64) (m := 6) (n := 242) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h480, h903]; sep_perm

private theorem runSymAddr_47 (pl : LinkPlacement) :
    runSymAddr pl 47 = pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.publicKeyDeserializeSym := by
  simpa [LinkPlacement.resolveTarget] using MainRun1a.runSymAddr_callee pl
    (d := { sym := 47,
            target := .sym LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.publicKeyDeserializeSym false,
            addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv }) (by decide)

private theorem runSymAddr_70 (pl : LinkPlacement) :
    runSymAddr pl 70 = pl.atomAddr cliTryAllocateInAtom.id := by
  rw [MainRun1a.runSymAddr_callee pl
    (d := { sym := 70,
            target := .atom LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtomId 0,
            addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv }) (by decide)]
  simp [LinkPlacement.resolveTarget]; rfl

private theorem runSymAddr_71 (pl : LinkPlacement) :
    runSymAddr pl 71 =
      pl.atomAddr LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom.id := by
  rw [MainRun1a.runSymAddr_callee pl
    (d := { sym := 71,
            target := .atom LibsignalBinary.Generated.Cli.rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtomId 0,
            addend := 0, ccId := 8, stackNeed := 0, flavor := .sysv }) (by decide)]
  simp [LinkPlacement.resolveTarget]; rfl

private theorem run_wpOps_undef64 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h : ∀ v : BitVec 64, P ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab rest (Val.int .w64 v :: env) k) :
    P ⊢ runWpOps (onExit := onExit) pl ctx maxCallee ab (Op.undef (.int .w64) :: rest) env k := by
  dsimp only [runWpOps]
  change (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab).logic.Entails _ _
  refine ProofLib.V4.Tactics.wpOps_undef_erased ?_
  intro v hv
  cases v with
  | int w bv =>
    cases w <;> cases hv
    exact h bv
  | _ => cases hv

/-- Splits `ptsTo p .full file` when `splitSigned file = some (id, keyRaw, sig)` into
4-byte id prefix, `keyRaw` at `p + 4`, and 64-byte `sig` at `p + 4 + keyRaw.length`. -/
private theorem ptsTo_splitSigned_parts {p : BitVec 64} {file keyRaw sig : List (BitVec 8)}
    {id : BitVec 32} (hss : splitSigned file = some (id, keyRaw, sig))
    (hBnd : p.toNat + file.length ≤ 2 ^ 64) :
    ptsTo p .full file =
      ptsTo p .full (file.take 4) ∗
      ptsTo (p + 4#64) .full keyRaw ∗
      ptsTo (p + 4#64 + BitVec.ofNat 64 keyRaw.length) .full sig := by
  rcases splitSigned_eq hss with ⟨hEq, h4, h64, hLen⟩
  conv_lhs => rw [hEq]
  rw [List.append_assoc]
  rw [ptsTo_append (addr := p) (dq := .full) (bs1 := file.take 4) (bs2 := keyRaw ++ sig) (by rw [List.length_append]; omega)]
  rw [h4]
  rw [ptsTo_append (addr := p + 4#64) (dq := .full) (bs1 := keyRaw) (bs2 := sig) (by omega)]

/-- Splits `PublicKeyAt (p + 1#64) .full pk` into the five fields loaded by `B232`:
`q0 @ +1`, `w8 @ +9`, `w12 @ +13`, `q16 @ +17`, `q24 @ +25`. -/
private theorem ptsTo_spk32_split (p : BitVec 64) (pk : PublicKey)
    (_hBnd : (p + 1#64).toNat + 32 ≤ 2 ^ 64) :
    PublicKeyAt (p + 1#64) .full pk ⊢
      ptsToU64 (p + 1#64) .full (word64OfBytesLE pk.bytes.toList 0) ∗
      ptsToU32 (p + 9#64) .full (word32OfBytesLE pk.bytes.toList 8) ∗
      ptsToU32 (p + 13#64) .full (word32OfBytesLE pk.bytes.toList 12) ∗
      ptsToU64 (p + 17#64) .full (word64OfBytesLE pk.bytes.toList 16) ∗
      ptsToU64 (p + 25#64) .full (word64OfBytesLE pk.bytes.toList 24) := by
  unfold PublicKeyAt
  refine AtomSep.pure_sepConj_elim_left fun _ => ?_
  have h32 : pk.bytes.toList.length = 32 := by simp
  set bs := pk.bytes.toList
  have hCat : bs =
      leBytes64 (word64OfBytesLE bs 0) ++
      leBytes32 (word32OfBytesLE bs 8) ++
      leBytes32 (word32OfBytesLE bs 12) ++
      leBytes64 (word64OfBytesLE bs 16) ++
      leBytes64 (word64OfBytesLE bs 24) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega),
        AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 8) (by omega),
        AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 12) (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 16) (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 24) (by omega)]
    have hD24 : (bs.drop 24).take 8 = bs.drop 24 := List.take_of_length_le (by simp [h32])
    rw [hD24]
    have h4 : (bs.drop 16).take 8 ++ bs.drop 24 = bs.drop 16 := by
      simpa [List.drop_drop] using List.take_append_drop 8 (bs.drop 16)
    have h3 : (bs.drop 12).take 4 ++ bs.drop 16 = bs.drop 12 := by
      simpa [List.drop_drop] using List.take_append_drop 4 (bs.drop 12)
    have h2 : (bs.drop 8).take 4 ++ bs.drop 12 = bs.drop 8 := by
      simpa [List.drop_drop] using List.take_append_drop 4 (bs.drop 8)
    have h1 : bs.take 8 ++ bs.drop 8 = bs := List.take_append_drop 8 bs
    simp only [List.append_assoc, List.drop_zero]
    rw [h4, h3, h2, h1]
  have hSplit : ptsTo (p + 1#64) .full bs =
      ptsToU64 (p + 1#64) .full (word64OfBytesLE bs 0) ∗
      ptsToU32 (p + 9#64) .full (word32OfBytesLE bs 8) ∗
      ptsToU32 (p + 13#64) .full (word32OfBytesLE bs 12) ∗
      ptsToU64 (p + 17#64) .full (word64OfBytesLE bs 16) ∗
      ptsToU64 (p + 25#64) .full (word64OfBytesLE bs 24) := by
    conv_lhs => rw [hCat]
    simp only [List.append_assoc]
    rw [ptsTo_append (addr := p + 1#64) (dq := .full) (by simp),
        ptsTo_append (addr := (p + 1#64) + BitVec.ofNat 64 (leBytes64 (word64OfBytesLE bs 0)).length) (dq := .full) (by simp),
        ptsTo_append (addr := ((p + 1#64) + BitVec.ofNat 64 (leBytes64 (word64OfBytesLE bs 0)).length) + BitVec.ofNat 64 (leBytes32 (word32OfBytesLE bs 8)).length) (dq := .full) (by simp),
        ptsTo_append (addr := (((p + 1#64) + BitVec.ofNat 64 (leBytes64 (word64OfBytesLE bs 0)).length) + BitVec.ofNat 64 (leBytes32 (word32OfBytesLE bs 8)).length) + BitVec.ofNat 64 (leBytes32 (word32OfBytesLE bs 12)).length) (dq := .full) (by simp)]
    simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length, BitVec.add_assoc, BitVec.reduceAdd]
    rfl
  exact Entails.of_eq hSplit

private theorem bupd_forget_1232_48_spkOk (p : BitVec 64) (q0 q16 q24 : BitVec 64)
    (w8 w12 : BitVec 32) (pad7 : List (BitVec 8)) (hpad7 : pad7.length = 7) :
    (ptsToU8 p .full 0#8 ∗ ptsToU64 (p + 1#64) .full q0 ∗
      ptsToU32 (p + 9#64) .full w8 ∗ ptsToU32 (p + 13#64) .full w12 ∗
      ptsToU64 (p + 17#64) .full q16 ∗ ptsToU64 (p + 25#64) .full q24 ∗
      ptsTo (p + 33#64) .full pad7 ∗ ptsToUninit (p + 40#64) 8) ⊢
      |==> (ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 24) := by
  refine Entails.trans (sepConj_mono (bupd_forget_bytes p [0#8] rfl)
    (sepConj_mono (bupd_forget_u64 (p + 1#64) q0)
      (sepConj_mono (bupd_forget_u32 (p + 9#64) w8)
        (sepConj_mono (bupd_forget_u32 (p + 13#64) w12)
          (sepConj_mono (bupd_forget_u64 (p + 17#64) q16)
            (sepConj_mono (bupd_forget_u64 (p + 25#64) q24)
              (sepConj_mono (bupd_forget_bytes (p + 33#64) pad7 hpad7) (AtomSep.bupd_intro _)))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (bupd_merge _ _))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
  have hEq : ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 24 =
      ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 8 ∗ ptsToUninit (p + 9#64) 4 ∗
      ptsToUninit (p + 13#64) 4 ∗ ptsToUninit (p + 17#64) 8 ∗ ptsToUninit (p + 25#64) 8 ∗
      ptsToUninit (p + 33#64) 7 ∗ ptsToUninit (p + 40#64) 8 := by
    have h48 : ptsToUninit p 48 = ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 24 :=
      ptsToUninit_add (addr := p) (m := 24) (n := 24) (by decide)
    rw [← h48]
    rw [ptsToUninit_add (addr := p) (m := 1) (n := 47) (by decide),
        ptsToUninit_add (addr := p + 1#64) (m := 8) (n := 39) (by decide),
        ptsToUninit_add (addr := (p + 1#64) + 8#64) (m := 4) (n := 35) (by decide),
        ptsToUninit_add (addr := ((p + 1#64) + 8#64) + 4#64) (m := 4) (n := 31) (by decide),
        ptsToUninit_add (addr := (((p + 1#64) + 8#64) + 4#64) + 4#64) (m := 8) (n := 23) (by decide),
        ptsToUninit_add (addr := ((((p + 1#64) + 8#64) + 4#64) + 4#64) + 8#64) (m := 8) (n := 15) (by decide),
        ptsToUninit_add (addr := (((((p + 1#64) + 8#64) + 4#64) + 4#64) + 8#64) + 8#64) (m := 7) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.of_eq hEq.symm

private theorem bupd_forget_1232_48_tryAlloc (p : BitVec 64) (w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToUninit (p + 24#64) 24) ⊢ |==> ptsToUninit p 48 := by
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ∗
        ptsToUninit (p + 24#64) 24) ?_
  refine Entails.trans (sepConj_mono (bupd_forget_u64_3 p w0 w1 w2 rfl rfl) (AtomSep.bupd_intro _))
    (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
  exact Entails.of_eq (ptsToUninit_add (addr := p) (m := 24) (n := 24) (by decide)).symm

private theorem bupd_forget_1232_48_kemOk (p : BitVec 64) (w0 w1 w2 : BitVec 64)
    (pad24 : List (BitVec 8)) (hpad24 : pad24.length = 24) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsTo (p + 24#64) .full pad24) ⊢
      |==> (ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 24) := by
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ∗
        ptsTo (p + 24#64) .full pad24) ?_
  refine Entails.trans (sepConj_mono (bupd_forget_u64_3 p w0 w1 w2 rfl rfl)
    (bupd_forget_bytes (p + 24#64) pad24 hpad24)) (bupd_merge _ _)

private theorem leBytes32_ofLe32 (b0 b1 b2 b3 : BitVec 8) :
    leBytes32 (ofLe32 b0 b1 b2 b3) = [b0, b1, b2, b3] :=
  AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp)

private theorem sroa_b251_err (w0 w1 w2 w3 w4 w5 : BitVec 64) :
    SroaSpeV5 w2 (w1 >>> 32) w1
      (w3 >>> 56) w3 w0 w4 w5 (w3 >>> 32)
      (BitVec.zeroExtend 64 (w3.truncate 32 >>> 8)) (w2 >>> 56)
      w0 w1 w2 w3 w4 w5 := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 32 by omega, show 8 + i < 64 by omega]

/-! ## 2. Error Handlers (`B229` SPK Deserialize Error, `B243` KPK Deserialize Error) -/

/-- `B229 → B230/B241 → B231/B247/B242 → B249 → finish_b292_ok`: handles
`PublicKey::deserialize spkKeyRaw = .error err`. -/
private theorem run_b229_spk_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr kPtr sPtr rPtr lPtr bPtr : BitVec 64)
    (kCap sCap rCap lCap bCap spkKeyLen : Nat) (qTail : BitVec 128)
    (rName lName : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState)
    (err : SignalProtocolError) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hk63 : kCap < 2 ^ 63) (hs63 : sCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64) (hb63 : bCap < 2 ^ 63)
    (hRet :
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToUninit (ab 0 + 272#64) 8 ∗
      ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToUninit (ab 0 + 284#64) 4 ∗
      ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
      ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
      ptsToUninit (ab 0 + 344#64) 16 ∗ ptsToU64 (ab 0 + 360#64) .full sPtr ∗
      ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToUninit (ab 0 + 376#64) 32 ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToUninit (ab 0 + 424#64) 16 ∗ ptsToU64 (ab 0 + 440#64) .full lPtr ∗
      ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (ab 0 + 456#64) .full bPtr ∗
      ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToUninit (ab 0 + 544#64) 9 ∗
      ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 952#64) 7 ∗ ptsToUninit (ab 0 + 984#64) 6 ∗
      CurvePubKeyResultOwn (ab 0 + 1232#64) .full (.error err) ∗ ptsToUninit (ab 0 + 1272#64) 8 ∗
      ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame3Gap (ab 0) ∗
      RawHeapBuf m.Block kCap kPtr ∗ RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      RawHeapBuf m.Block bCap bPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 229
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 (BitVec.ofNat 64 spkKeyLen), Val.int .w64 64#64] := by
  have hSplit376 : ptsToUninit (ab 0 + 376#64) 32 ⊢
      ptsToUninit (ab 0 + 376#64) 16 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 376#64) (m := 16) (n := 16) (by decide),
          ptsToUninit_add (addr := (ab 0 + 376#64) + 16#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  have hFinish249 :
      ∀ (x8 x9 x12 : BitVec 64) (tag : Nat),
        Protocol.DefsLayout.isSpeCopyTag tag = true → x12 = speTagBaseWord + BitVec.ofNat 64 tag →
        (ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToUninit (ab 0 + 272#64) 8 ∗
          ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToUninit (ab 0 + 284#64) 4 ∗
          ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
          ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
          ptsToUninit (ab 0 + 344#64) 16 ∗ ptsToU64 (ab 0 + 360#64) .full sPtr ∗
          ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
          ptsToUninit (ab 0 + 376#64) 16 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 ∗
          ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
          ptsToUninit (ab 0 + 424#64) 16 ∗ ptsToU64 (ab 0 + 440#64) .full lPtr ∗
          ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (ab 0 + 456#64) .full bPtr ∗
          ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToUninit (ab 0 + 544#64) 9 ∗
          ptsToU128 (ab 0 + 608#64) .full qTail ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          ptsToUninit (ab 0 + 952#64) 7 ∗ ptsToUninit (ab 0 + 984#64) 6 ∗
          (|==> ptsToUninit (ab 0 + 1232#64) 48) ∗
          ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame3Gap (ab 0) ∗
          RawHeapBuf m.Block kCap kPtr ∗ RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          RawHeapBuf m.Block bCap bPtr ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 249
            [Val.int .w64 x8, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
             Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 (BitVec.ofNat 64 spkKeyLen),
             Val.int .w64 x9, Val.int .w64 64#64, Val.int .w64 x12] := by
    intro x8 x9 x12 tag htag hx12
    dsimp only [runWpBlock]; prog_enter
    refine run_wpOps_undef64 fun u0 => run_wpOps_undef64 fun u1 =>
      run_wpOps_undef64 fun u2 => run_wpOps_undef64 fun u3 => run_wpOps_undef64 fun u4 => ?_
    dsimp only [runWpOps]
    v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
    dsimp only [wpOps]; prog_term
    -- Forget `296 (kPtr)` and `336 (kCap)` + `|==> ptsToUninit 1232 48` and merge `InitFrame3Gap → InitFrame2Gap`.
    have hForgK : (ptsToU64 (ab 0 + 296#64) .full kPtr ∗ ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap)) ⊢
        |==> (ptsToUninit (ab 0 + 296#64) 8 ∗ ptsToUninit (ab 0 + 336#64) 8) :=
      Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 296#64) _) (bupd_forget_u64 (ab 0 + 336#64) _))
        (bupd_merge _ _)
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU64 (ab 0 + 296#64) .full kPtr ∗ ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap)) ∗
          (|==> ptsToUninit (ab 0 + 1232#64) 48)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono hForgK Entails.rfl) (bupd_merge _ _))) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 292 (by decide) _) ?_
    have hJoin288 : ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToUninit (ab 0 + 296#64) 8 =
        ptsToUninit (ab 0 + 288#64) 16 := by
      rw [ptsToUninit_add (addr := ab 0 + 288#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hJoin304 : ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToUninit (ab 0 + 336#64) 8 ∗
        ptsToUninit (ab 0 + 344#64) 16 = ptsToUninit (ab 0 + 304#64) 56 := by
      rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 32) (n := 24) (by decide),
          ptsToUninit_add (addr := (ab 0 + 304#64) + 32#64) (m := 8) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToUninit (ab 0 + 272#64) 8 ∗
            ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToUninit (ab 0 + 284#64) 4 ∗
            (ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToUninit (ab 0 + 296#64) 8) ∗
            ptsToUninit (ab 0 + 544#64) 9 ∗ ptsToUninit (ab 0 + 952#64) 7 ∗
            ptsToUninit (ab 0 + 984#64) 6 ∗ InitFrame3Gap (ab 0)) ∗
          (ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToUninit (ab 0 + 336#64) 8 ∗
            ptsToUninit (ab 0 + 344#64) 16)) ∗ _) ?_
    rw [hJoin288, hJoin304]
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono (merge_init_frame3_to_2 (ab 0)) Entails.rfl)) ?_
    rcases sroaSpeV5_exists_any (BitVec.ofNat 64 spkKeyLen) (x8 >>> 32)
      (BitVec.zeroExtend 64 (x8.truncate 32 ||| (x9.truncate 32 &&& 255#32))) 64#64 x8 x12 u0 u1 u2 u3 u4
      with ⟨w1, w2, w3, w4, w5, hsroa⟩
    have hSpe := pack_spe_copy_detached6 m.Block (tag := tag) htag w1 w2 w3 w4 w5
    rw [← hx12] at hSpe
    refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm) (Entails.trans (sepConj_mono_left _ hSpe) ?_)
    refine Entails.trans ?_
      (finish_b292_ok (maxCallee := maxCallee) m storesPtr sretPtr kPtr sPtr rPtr lPtr bPtr
        kCap sCap rCap lCap bCap qTail (BitVec.ofNat 64 spkKeyLen) (x8 >>> 32)
        (BitVec.zeroExtend 64 (x8.truncate 32 ||| (x9.truncate 32 &&& 255#32))) 64#64 x8 x12
        u0 u1 u2 u3 u4 x12 w1 w2 w3 w4 w5 rName lName rDev st pa sa F
        hpl_d hctx_d hrt hm hAbBnd hsret hStack hk63 hs63 hr63 hlLe hl63 hlNe hb63 hsroa hRet)
    dsimp only [Val.encodeLE, Val.as64]; sep_perm
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 376#64) 32 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hSplit376) ?_
  cases err with
  | noKeyTypeIdentifier =>
    dsimp only [CurvePubKeyResultOwn]
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ pad7 tail24 : List (BitVec 8),
          ⌜(ab 0 + 1232#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail24.length = 24⌝ ∗
          ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1232#64 + 1#64) .full pad7 ∗
          ptsToU64 (ab 0 + 1232#64 + 8#64) .full 0#64 ∗ ptsTo (ab 0 + 1232#64 + 16#64) .full tail24) ∗ _) ?_
    refine sepExists_l fun pad7 => sepExists_l fun tail24 => pure_l fun ⟨_, hpad7, htail24⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hSplit0 : ptsToU64 (ab 0 + 1240#64) .full 0#64 =
        ptsToU8 (ab 0 + 1240#64) .full 0#8 ∗ ptsTo (ab 0 + 1241#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
      dsimp only [ptsToU64, ptsToU8]
      simpa [leBytes64, BitVec.add_assoc, BitVec.reduceAdd] using
        ptsTo_append (addr := ab 0 + 1240#64) (dq := .full) (bs1 := [0#8]) (bs2 := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (by decide)
    rw [hSplit0]
    dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    prog_enter; refine run_wpOps_undef64 fun u => ?_
    dsimp only [runWpOps]
    v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    have hForg1232 : (ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1233#64) .full pad7 ∗
        (ptsToU8 (ab 0 + 1240#64) .full 0#8 ∗ ptsTo (ab 0 + 1241#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) ∗
        ptsTo (ab 0 + 1248#64) .full tail24 ∗ ptsToUninit (ab 0 + 1272#64) 8) ⊢
        |==> ptsToUninit (ab 0 + 1232#64) 48 := by
      rw [← hSplit0]
      refine Entails.trans (sepConj_mono (bupd_forget_bytes (ab 0 + 1232#64) [1#8] rfl)
        (sepConj_mono (bupd_forget_bytes (ab 0 + 1233#64) pad7 hpad7)
          (sepConj_mono (bupd_forget_u64 (ab 0 + 1240#64) 0#64)
            (sepConj_mono (bupd_forget_bytes (ab 0 + 1248#64) tail24 htail24) (AtomSep.bupd_intro _))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hEq : ptsToUninit (ab 0 + 1232#64) 48 =
          ptsToUninit (ab 0 + 1232#64) 1 ∗ ptsToUninit (ab 0 + 1233#64) 7 ∗
          ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 24 ∗ ptsToUninit (ab 0 + 1272#64) 8 := by
        rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 1) (n := 47) (by decide),
            ptsToUninit_add (addr := (ab 0 + 1232#64) + 1#64) (m := 7) (n := 40) (by decide),
            ptsToUninit_add (addr := ((ab 0 + 1232#64) + 1#64) + 7#64) (m := 8) (n := 32) (by decide),
            ptsToUninit_add (addr := (((ab 0 + 1232#64) + 1#64) + 7#64) + 8#64) (m := 24) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq hEq.symm
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1233#64) .full pad7 ∗
          (ptsToU8 (ab 0 + 1240#64) .full 0#8 ∗ ptsTo (ab 0 + 1241#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) ∗
          ptsTo (ab 0 + 1248#64) .full tail24 ∗ ptsToUninit (ab 0 + 1272#64) 8) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hForg1232) ?_
    exact Entails.trans (by sep_perm) (hFinish249 0#64 u 9223372036854775815#64 7 (by decide) (by decide))
  | badKeyType t =>
    dsimp only [CurvePubKeyResultOwn]
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ pad7 tail30 : List (BitVec 8),
          ⌜(ab 0 + 1232#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail30.length = 30⌝ ∗
          ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1232#64 + 1#64) .full pad7 ∗
          ptsTo (ab 0 + 1232#64 + 8#64) .full [1#8, t] ∗ ptsTo (ab 0 + 1232#64 + 10#64) .full tail30) ∗ _) ?_
    refine sepExists_l fun pad7 => sepExists_l fun tail30 => pure_l fun ⟨_, hpad7, htail30⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hSplit1 : ptsTo (ab 0 + 1240#64) .full [1#8, t] =
        ptsToU8 (ab 0 + 1240#64) .full 1#8 ∗ ptsToU8 (ab 0 + 1241#64) .full t := by
      dsimp only [ptsToU8]
      simpa [BitVec.add_assoc, BitVec.reduceAdd] using
        ptsTo_append (addr := ab 0 + 1240#64) (dq := .full) (bs1 := [1#8]) (bs2 := [t]) (by simp)
    rw [hSplit1]
    dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    have hForg1232 : (ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1233#64) .full pad7 ∗
        ptsToU8 (ab 0 + 1240#64) .full 1#8 ∗ ptsToU8 (ab 0 + 1241#64) .full t ∗
        ptsTo (ab 0 + 1242#64) .full tail30 ∗ ptsToUninit (ab 0 + 1272#64) 8) ⊢
        |==> ptsToUninit (ab 0 + 1232#64) 48 := by
      refine Entails.trans (sepConj_mono (bupd_forget_bytes (ab 0 + 1232#64) [1#8] rfl)
        (sepConj_mono (bupd_forget_bytes (ab 0 + 1233#64) pad7 hpad7)
          (sepConj_mono (bupd_forget_bytes (ab 0 + 1240#64) [1#8] rfl)
            (sepConj_mono (bupd_forget_bytes (ab 0 + 1241#64) [t] rfl)
              (sepConj_mono (bupd_forget_bytes (ab 0 + 1242#64) tail30 htail30) (AtomSep.bupd_intro _)))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hEq : ptsToUninit (ab 0 + 1232#64) 48 =
          ptsToUninit (ab 0 + 1232#64) 1 ∗ ptsToUninit (ab 0 + 1233#64) 7 ∗
          ptsToUninit (ab 0 + 1240#64) 1 ∗ ptsToUninit (ab 0 + 1241#64) 1 ∗
          ptsToUninit (ab 0 + 1242#64) 30 ∗ ptsToUninit (ab 0 + 1272#64) 8 := by
        rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 1) (n := 47) (by decide),
            ptsToUninit_add (addr := (ab 0 + 1232#64) + 1#64) (m := 7) (n := 40) (by decide),
            ptsToUninit_add (addr := ((ab 0 + 1232#64) + 1#64) + 7#64) (m := 1) (n := 39) (by decide),
            ptsToUninit_add (addr := (((ab 0 + 1232#64) + 1#64) + 7#64) + 1#64) (m := 1) (n := 38) (by decide),
            ptsToUninit_add (addr := ((((ab 0 + 1232#64) + 1#64) + 7#64) + 1#64) + 1#64) (m := 30) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq hEq.symm
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1233#64) .full pad7 ∗
          ptsToU8 (ab 0 + 1240#64) .full 1#8 ∗ ptsToU8 (ab 0 + 1241#64) .full t ∗
          ptsTo (ab 0 + 1242#64) .full tail30 ∗ ptsToUninit (ab 0 + 1272#64) 8) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hForg1232) ?_
    exact Entails.trans (by sep_perm)
      (hFinish249 0#64 (BitVec.zeroExtend 64 t) 9223372036854775816#64 8 (by decide) (by decide))
  | badKeyLength n =>
    dsimp only [CurvePubKeyResultOwn]
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ pad7 tail16 : List (BitVec 8),
          ⌜(ab 0 + 1232#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16⌝ ∗
          ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1232#64 + 1#64) .full pad7 ∗
          ptsToU64 (ab 0 + 1232#64 + 8#64) .full 2#64 ∗
          ptsToU64 (ab 0 + 1232#64 + 16#64) .full (BitVec.ofNat 64 n) ∗
          ptsTo (ab 0 + 1232#64 + 24#64) .full tail16) ∗ _) ?_
    refine sepExists_l fun pad7 => sepExists_l fun tail16 => pure_l fun ⟨_, hpad7, htail16⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hSplit2 : ptsToU64 (ab 0 + 1240#64) .full 2#64 =
        ptsToU8 (ab 0 + 1240#64) .full 2#8 ∗ ptsTo (ab 0 + 1241#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
      dsimp only [ptsToU64, ptsToU8]
      simpa [leBytes64, BitVec.add_assoc, BitVec.reduceAdd] using
        ptsTo_append (addr := ab 0 + 1240#64) (dq := .full) (bs1 := [2#8]) (bs2 := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (by decide)
    rw [hSplit2]
    dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    have hForg1232 : (ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1233#64) .full pad7 ∗
        (ptsToU8 (ab 0 + 1240#64) .full 2#8 ∗ ptsTo (ab 0 + 1241#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) ∗
        ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 n) ∗
        ptsTo (ab 0 + 1256#64) .full tail16 ∗ ptsToUninit (ab 0 + 1272#64) 8) ⊢
        |==> ptsToUninit (ab 0 + 1232#64) 48 := by
      rw [← hSplit2]
      refine Entails.trans (sepConj_mono (bupd_forget_bytes (ab 0 + 1232#64) [1#8] rfl)
        (sepConj_mono (bupd_forget_bytes (ab 0 + 1233#64) pad7 hpad7)
          (sepConj_mono (bupd_forget_u64 (ab 0 + 1240#64) 2#64)
            (sepConj_mono (bupd_forget_u64 (ab 0 + 1248#64) (BitVec.ofNat 64 n))
              (sepConj_mono (bupd_forget_bytes (ab 0 + 1256#64) tail16 htail16) (AtomSep.bupd_intro _)))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hEq : ptsToUninit (ab 0 + 1232#64) 48 =
          ptsToUninit (ab 0 + 1232#64) 1 ∗ ptsToUninit (ab 0 + 1233#64) 7 ∗
          ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 8 ∗
          ptsToUninit (ab 0 + 1256#64) 16 ∗ ptsToUninit (ab 0 + 1272#64) 8 := by
        rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 1) (n := 47) (by decide),
            ptsToUninit_add (addr := (ab 0 + 1232#64) + 1#64) (m := 7) (n := 40) (by decide),
            ptsToUninit_add (addr := ((ab 0 + 1232#64) + 1#64) + 7#64) (m := 8) (n := 32) (by decide),
            ptsToUninit_add (addr := (((ab 0 + 1232#64) + 1#64) + 7#64) + 8#64) (m := 8) (n := 24) (by decide),
            ptsToUninit_add (addr := ((((ab 0 + 1232#64) + 1#64) + 7#64) + 8#64) + 8#64) (m := 16) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq hEq.symm
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1233#64) .full pad7 ∗
          (ptsToU8 (ab 0 + 1240#64) .full 2#8 ∗ ptsTo (ab 0 + 1241#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) ∗
          ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 n) ∗
          ptsTo (ab 0 + 1256#64) .full tail16 ∗ ptsToUninit (ab 0 + 1272#64) 8) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hForg1232) ?_
    exact Entails.trans (by sep_perm)
      (hFinish249 (BitVec.ofNat 64 n &&& 18446744073709551360#64) (BitVec.ofNat 64 n)
        9223372036854775817#64 9 (by decide) (by decide))
  | _ =>
    dsimp only [CurvePubKeyResultOwn]
    exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (AtomSep.pure_sepConj_elim_left False.elim)

/-- `B243 → B244 (dealloc spkSigBuf) → B251 → finish_b292_ok`: handles
`kem::Key<Public>::deserialize kpkKeyRaw = .error err`. -/
private theorem run_b243_kpk_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr spkSigBuf kPtr sPtr rPtr lPtr bPtr : BitVec 64)
    (kCap sCap rCap lCap bCap : Nat) (qTail : BitVec 128)
    (w0 w1 w2 w3 w4 w5 : BitVec 64)
    (rName lName : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState)
    (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee) (hSpkSigNe : spkSigBuf ≠ 0#64)
    (hk63 : kCap < 2 ^ 63) (hs63 : sCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64) (hb63 : bCap < 2 ^ 63)
    (hRet :
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗
      ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToUninit (ab 0 + 284#64) 4 ∗
      ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
      ptsToUninit (ab 0 + 304#64) 16 ∗ ptsToU64 (ab 0 + 320#64) .full w2 ∗
      ptsToUninit (ab 0 + 328#64) 8 ∗ ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
      ptsToU64 (ab 0 + 344#64) .full w0 ∗ ptsToUninit (ab 0 + 352#64) 8 ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToU64 (ab 0 + 376#64) .full w1 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗
      ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToUninit (ab 0 + 424#64) 8 ∗ ptsToUninit (ab 0 + 432#64) 8 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
      ptsToUninit (ab 0 + 544#64) 9 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 952#64) 7 ∗ ptsToUninit (ab 0 + 984#64) 6 ∗
      ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
      ptsToU64 (ab 0 + 1248#64) .full w2 ∗ ptsToU64 (ab 0 + 1256#64) .full w3 ∗
      ptsToU64 (ab 0 + 1264#64) .full w4 ∗ ptsToU64 (ab 0 + 1272#64) .full w5 ∗
      ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame3Gap (ab 0) ∗
      SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
      ptsToUninit spkSigBuf 64 ∗ m.Block spkSigBuf 64 ∗
      RawHeapBuf m.Block kCap kPtr ∗ RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      RawHeapBuf m.Block bCap bPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 243
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap)] := by
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  dsimp only [wpOps]; prog_term
  -- Enter `B244`: `dealloc(spkSigBuf, 64, 1)`.
  prog_enter; v5_ipm_do (prog_steps 12)
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit spkSigBuf 64 ∗ m.Block spkSigBuf 64 ∗ m.Heap pa sa ∗ _) ?_
  refine run_call_dealloc (maxCallee := maxCallee) m spkSigBuf 64 pa sa _ hpl_d hrt hm (by omega) hSpkSigNe rfl ?_
  dsimp only [runWpOps]
  v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
  -- Enter `B251` → `B292`.
  prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
  have hForgAll :
      (ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗
        (ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToU64 (ab 0 + 296#64) .full kPtr) ∗
        ptsToU64 (ab 0 + 320#64) .full w2 ∗
        (ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (ab 0 + 344#64) .full w0) ∗
        ptsToU64 (ab 0 + 376#64) .full w1 ∗ ptsToU64 (ab 0 + 424#64) .full w5 ∗
        (ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
          ptsToU64 (ab 0 + 1248#64) .full w2) ∗
        (ptsToU64 (ab 0 + 1256#64) .full w3 ∗ ptsToU64 (ab 0 + 1264#64) .full w4 ∗
          ptsToU64 (ab 0 + 1272#64) .full w5)) ⊢
      |==> (ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 288#64) 16 ∗
            ptsToUninit (ab 0 + 320#64) 8 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗
            ptsToUninit (ab 0 + 376#64) 8 ∗ ptsToUninit (ab 0 + 424#64) 8 ∗
            ptsToUninit (ab 0 + 1232#64) 48) := by
    refine Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 272#64) _)
      (sepConj_mono (bupd_forget_u64_2 (ab 0 + 288#64) _ _)
        (sepConj_mono (bupd_forget_u64 (ab 0 + 320#64) _)
          (sepConj_mono (bupd_forget_u64_2 (ab 0 + 336#64) _ _)
            (sepConj_mono (bupd_forget_u64 (ab 0 + 376#64) _)
              (sepConj_mono (bupd_forget_u64 (ab 0 + 424#64) _)
                (sepConj_mono (bupd_forget_u64_3 (ab 0 + 1232#64) _ _ _)
                  (bupd_forget_u64_3 (ab 0 + 1256#64) _ _ _)))))))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (bupd_merge _ _))))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    have h1232 : ptsToUninit (ab 0 + 1232#64) 48 =
        ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 24 := by
      rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 24) (n := 24) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [h1232]; sep_perm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗
        (ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToU64 (ab 0 + 296#64) .full kPtr) ∗
        ptsToU64 (ab 0 + 320#64) .full w2 ∗
        (ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (ab 0 + 344#64) .full w0) ∗
        ptsToU64 (ab 0 + 376#64) .full w1 ∗ ptsToU64 (ab 0 + 424#64) .full w5 ∗
        (ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
          ptsToU64 (ab 0 + 1248#64) .full w2) ∗
        (ptsToU64 (ab 0 + 1256#64) .full w3 ∗ ptsToU64 (ab 0 + 1264#64) .full w4 ∗
          ptsToU64 (ab 0 + 1272#64) .full w5)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hForgAll) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 292 (by decide) _) ?_
  have hJoin304 : ptsToUninit (ab 0 + 304#64) 16 ∗ ptsToUninit (ab 0 + 320#64) 8 ∗
      ptsToUninit (ab 0 + 328#64) 8 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗
      ptsToUninit (ab 0 + 352#64) 8 = ptsToUninit (ab 0 + 304#64) 56 := by
    rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 16) (n := 40) (by decide),
        ptsToUninit_add (addr := (ab 0 + 304#64) + 16#64) (m := 8) (n := 32) (by decide),
        ptsToUninit_add (addr := ((ab 0 + 304#64) + 16#64) + 8#64) (m := 8) (n := 24) (by decide),
        ptsToUninit_add (addr := (((ab 0 + 304#64) + 16#64) + 8#64) + 8#64) (m := 16) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hJoin376 : ptsToUninit (ab 0 + 376#64) 8 ∗ ptsToUninit (ab 0 + 384#64) 8 =
      ptsToUninit (ab 0 + 376#64) 16 := by
    rw [ptsToUninit_add (addr := ab 0 + 376#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hJoin424 : ptsToUninit (ab 0 + 424#64) 8 ∗ ptsToUninit (ab 0 + 432#64) 8 =
      ptsToUninit (ab 0 + 424#64) 16 := by
    rw [ptsToUninit_add (addr := ab 0 + 424#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToUninit (ab 0 + 272#64) 8 ∗
          ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToUninit (ab 0 + 284#64) 4 ∗
          ptsToUninit (ab 0 + 288#64) 16 ∗
          ptsToUninit (ab 0 + 544#64) 9 ∗ ptsToUninit (ab 0 + 952#64) 7 ∗
          ptsToUninit (ab 0 + 984#64) 6 ∗ InitFrame3Gap (ab 0)) ∗
        (ptsToUninit (ab 0 + 304#64) 16 ∗ ptsToUninit (ab 0 + 320#64) 8 ∗
          ptsToUninit (ab 0 + 328#64) 8 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗
          ptsToUninit (ab 0 + 352#64) 8) ∗
        (ptsToUninit (ab 0 + 376#64) 8 ∗ ptsToUninit (ab 0 + 384#64) 8) ∗
        (ptsToUninit (ab 0 + 424#64) 8 ∗ ptsToUninit (ab 0 + 432#64) 8)) ∗ _) ?_
  rw [hJoin304, hJoin376, hJoin424]
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono (merge_init_frame3_to_2 (ab 0)) Entails.rfl)) ?_
  refine Entails.trans ?_
    (finish_b292_ok (maxCallee := maxCallee) m storesPtr sretPtr kPtr sPtr rPtr lPtr bPtr
      kCap sCap rCap lCap bCap qTail w2 (w1 >>> 32) w1
      (w3 >>> 56) w3 w0 w4 w5 (w3 >>> 32)
      (BitVec.zeroExtend 64 (w3.truncate 32 >>> 8)) (w2 >>> 56) w0 w1 w2 w3 w4 w5
      rName lName rDev st pa sa F
      hpl_d hctx_d hrt hm hAbBnd hsret hStack hk63 hs63 hr63 hlLe hl63 hlNe hb63
      (sroa_b251_err w0 w1 w2 w3 w4 w5) hRet)
  sep_perm

/-! ## 3. Stage B First Half (`B228 → B235`: `PublicKey::deserialize spk` + `spkSig` Copy) -/

private theorem run_b228_to_b235_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (hpkDeser : ∀ sretPtr slicePtr dqSlice bs,
      AtomSep.AbiCallOk onExit (pl.symAddr ExtDepsProtocolLayout.publicKeyDeserializeSym) ctx
        (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs))
    (sretPtr storesPtr kPtr sPtr rPtr lPtr bPtr : BitVec 64)
    (kCap sCap rCap lCap bCap pa6 sa6 physFloor slotsFloor : Nat) (qTail : BitVec 128)
    (dqFs : Dfrac) (tree : FsTree)
    (rName bundleDir lName regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw opkFile : List (BitVec 8))
    (rDev : BitVec 8) (regId spkId kpkId : BitVec 32) (optId : Option (BitVec 32))
    (optPk : Option PublicKey) (ik : IdentityKey) (st : StoresState) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 8600 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ maxCallee)
    (hspkSplit : splitSigned spkFile = some (spkId, spkKeyRaw, spkSig))
    (hkLe : kpkFile.length ≤ kCap) (hk63 : kCap < 2 ^ 63) (hkNe : kPtr ≠ 0#64)
    (hsLe : spkFile.length ≤ sCap) (hs63 : sCap < 2 ^ 63) (hsNe : sPtr ≠ 0#64) (hsBnd : sPtr.toNat + sCap ≤ 2 ^ 64)
    (hrLe : regBs.length ≤ rCap) (hr63 : rCap < 2 ^ 63) (hrNe : rPtr ≠ 0#64)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hbLe : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hbNe : bPtr ≠ 0#64)
    (hPaIn : mallocPhysCost 64 ≤ pa6) (hSaIn : mallocSlotsCost 64 ≤ sa6)
    (hPaFl : physFloor ≤ pa6) (hSaFl : slotsFloor ≤ sa6)
    (hErr :
      (∃ err, PublicKey.deserialize spkKeyRaw = .error err) →
      ∀ (pa' sa' : Nat), physFloor ≤ pa' → slotsFloor ≤ sa' →
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗ F) ⊢
        retPost [])
    (hB235 :
      ∀ (spkPk : PublicKey) (spkSigBuf : BitVec 64),
        PublicKey.deserialize spkKeyRaw = .ok spkPk →
        spkSigBuf ≠ 0#64 → spkSigBuf.toNat + 64 ≤ 2 ^ 64 →
        (ctx ∗ OpkHold (ab 0) optId optPk ∗
          ptsToU64 (ab 0 + 240#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
          ptsToU64 (ab 0 + 248#64) .full (word64OfBytesLE spkPk.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 256#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
          ptsToU64 (ab 0 + 264#64) .full (word64OfBytesLE spkPk.bytes.toList 0) ∗
          ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 4 ∗
          ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
          ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
          ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
          ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64) ∗
          ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
          ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
          ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
          ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
          ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
          ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
          ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
          ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
          ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
          ptsToU128 (ab 0 + 608#64) .full qTail ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
          ptsToUninit (ab 0 + 9136#64) 48 ∗
          ptsToUninit (ab 0) 224 ∗ ptsToUninit (ab 0 + 480#64) 64 ∗
          ptsToUninit (ab 0 + 553#64) 55 ∗ ptsToUninit (ab 0 + 624#64) 48 ∗
          ptsToUninit (ab 0 + 704#64) 248 ∗ ptsToUninit (ab 0 + 959#64) 25 ∗
          ptsToUninit (ab 0 + 990#64) 242 ∗ ptsToUninit (ab 0 + 1280#64) 4688 ∗
          ptsToUninit (ab 0 + 6016#64) 3120 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗
          ptsTo spkSigBuf .full spkSig ∗ m.Block spkSigBuf 64 ∗
          ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile ∗
          ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗
          ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗
          m.Heap (pa6 - mallocPhysCost 64) (sa6 - mallocSlotsCost 64) ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 235
            [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
             Val.int .w64 (BitVec.ofNat 64 opkFile.length), Val.int .w64 spkSigBuf,
             Val.int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 12)),
             Val.int .w64 (BitVec.zeroExtend 64 kpkId), Val.int .w64 (ab 0 + 896#64),
             Val.int .w64 64#64, Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)]) :
    (ctx ∗ OpkHold (ab 0) optId optPk ∗
      ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 4 ∗
      ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
      ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
      ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
      ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64) ∗
      ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
      ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
      ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
      ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
      ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
      ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
      ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
      ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
      ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
      ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame3Gap (ab 0) ∗
      ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile ∗
      ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗
      ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
      ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa6 sa6 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 228
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 (BitVec.ofNat 64 opkFile.length),
         Val.int .w64 (BitVec.ofNat 64 spkKeyRaw.length),
         Val.int .w64 (BitVec.zeroExtend 64 kpkId),
         Val.int .w64 (ab 0 + 896#64), Val.int .w64 64#64,
         Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)] := by
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl := cliAllLoadedCtx_to_storesDrop hctx
  have hctx_mc : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl :=
    hrm_to_memcpy hctx
  have hSpkEq := splitSigned_eq hspkSplit
  have hSpkBnd : sPtr.toNat + spkFile.length ≤ 2 ^ 64 := by omega
  have hSpkKey63 : spkKeyRaw.length < 2 ^ 63 := by omega
  have hSpkKeyBnd : (sPtr + 4#64).toNat + spkKeyRaw.length ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hSpkSigBnd : (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length).toNat + 64 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
  have h1232Bnd40 : (ab 0 + 1232#64).toNat + 40 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1232#64 : BitVec 64).toNat = 1232 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h1232Bnd24 : (ab 0 + 1232#64).toNat + 24 ≤ 2 ^ 64 := by omega
  have h1233Bnd32 : ((ab 0 + 1232#64) + 1#64).toNat + 32 ≤ 2 ^ 64 := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [BitVec.toNat_add, show (1233#64 : BitVec 64).toNat = 1233 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hSplit48 : ptsToUninit (ab 0 + 1232#64) 48 ⊢
      ptsToUninit (ab 0 + 1232#64) 40 ∗ ptsToUninit (ab 0 + 1272#64) 8 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 40) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 1232#64) 48 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hSplit48) ?_
  have hPtsSpkSplit := ptsTo_splitSigned_parts hspkSplit hSpkBnd
  rw [hPtsSpkSplit]
  dsimp only [runWpBlock]; prog_enter; v5_ipm_do (prog_steps 5)
  have hPkOk := hpkDeser (ab 0 + 1232#64) (sPtr + 4#64) .full spkKeyRaw
  refine Entails.trans ?_
    (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (sretPtr := ab 0 + 1232#64) (xs := [sPtr + 4#64, BitVec.ofNat 64 spkKeyRaw.length])
      (abi := publicKeyDeserializeSpec (ab 0 + 1232#64) (sPtr + 4#64) .full spkKeyRaw)
      47 2 2 (by dsimp only [publicKeyDeserializeSpec]; omega) hPkOk (runSymAddr_47 pl) (by decide)
      rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [publicKeyDeserializeSpec, runRegsOfSret, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 40 ∗ ptsTo (sPtr + 4#64) .full spkKeyRaw) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hSpkKey63, h1232Bnd40, hSpkKeyBnd⟩ Entails.rfl)
    (AtomSep.sepImp_intro ?_)
  dsimp only [runWpOps]
  cases hpk : PublicKey.deserialize spkKeyRaw with
  | error err =>
    have hErrPeek : CurvePubKeyResultOwn (ab 0 + 1232#64) .full (.error err) ⊢
        ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗
          (ptsToU8 (ab 0 + 1232#64) .full 1#8 -∗ CurvePubKeyResultOwn (ab 0 + 1232#64) .full (.error err)) := by
      cases err with
      | noKeyTypeIdentifier =>
        dsimp only [CurvePubKeyResultOwn]
        refine AtomSep.sepExists_elim fun p7 => AtomSep.sepExists_elim fun t24 =>
          AtomSep.pure_sepConj_elim_left fun hp => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ _)
          (sepConj_mono Entails.rfl (AtomSep.sepImp_intro ?_))
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ p7)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ t24)
        exact pure_sepConj_intro_left hp (by sep_perm)
      | badKeyType t =>
        dsimp only [CurvePubKeyResultOwn]
        refine AtomSep.sepExists_elim fun p7 => AtomSep.sepExists_elim fun t30 =>
          AtomSep.pure_sepConj_elim_left fun hp => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ _)
          (sepConj_mono Entails.rfl (AtomSep.sepImp_intro ?_))
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ p7)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ t30)
        exact pure_sepConj_intro_left hp (by sep_perm)
      | badKeyLength n =>
        dsimp only [CurvePubKeyResultOwn]
        refine AtomSep.sepExists_elim fun p7 => AtomSep.sepExists_elim fun t16 =>
          AtomSep.pure_sepConj_elim_left fun hp => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ _)
          (sepConj_mono Entails.rfl (AtomSep.sepImp_intro ?_))
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ p7)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ t16)
        exact pure_sepConj_intro_left hp (by sep_perm)
      | _ =>
        dsimp only [CurvePubKeyResultOwn]
        exact AtomSep.pure_elim False.elim
    refine Entails.trans (by sep_perm : _ ⊢ CurvePubKeyResultOwn (ab 0 + 1232#64) .full (.error err) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hErrPeek) ?_
    v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗
          (ptsToU8 (ab 0 + 1232#64) .full 1#8 -∗ CurvePubKeyResultOwn (ab 0 + 1232#64) .full (.error err))) ∗
        (ptsTo sPtr .full (spkFile.take 4) ∗ ptsTo (sPtr + 4#64) .full spkKeyRaw ∗
          ptsTo (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) .full spkSig) ∗ _) ?_
    rw [← hPtsSpkSplit]
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (AtomSep.sepImp_elim Entails.rfl))) ?_
    -- Forget `OpkHold`, middle stack slots, and `VecU8Tail → RawHeapBuf` for `k, s, r, b`.
    have hForgMid : (ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
        ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
        ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64) ∗
        ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
        ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
        ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
        ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
        ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
        ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
        ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
        ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4) ⊢
        |==> (ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToUninit (ab 0 + 344#64) 16 ∗
              ptsToUninit (ab 0 + 376#64) 32 ∗ ptsToUninit (ab 0 + 424#64) 16) := by
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
              ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
              ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64)) ∗
            ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
            ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
            ptsToU32 (ab 0 + 356#64) .full regId ∗
            (ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
              ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
              ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId)) ∗
            ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
            ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
            ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (Entails.trans (sepConj_mono (bupd_forget_u64_3 (ab 0 + 304#64) _ _ _)
          (sepConj_mono (bupd_forget_u64 (ab 0 + 328#64) _)
            (sepConj_mono (bupd_forget_u64 (ab 0 + 344#64) _)
              (sepConj_mono (bupd_forget_u32 (ab 0 + 356#64) _)
                (sepConj_mono (bupd_forget_u64_3 (ab 0 + 376#64) _ _ _)
                  (sepConj_mono (bupd_forget_u64 (ab 0 + 400#64) _)
                    (sepConj_mono (bupd_forget_u64 (ab 0 + 424#64) _) (bupd_forget_u32 (ab 0 + 432#64) _))))))))
          (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))))
            (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))))
              (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))
                (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))
                  (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))
                    (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)))))))))
        (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
      have hE1 : ptsToUninit (ab 0 + 304#64) 32 = ptsToUninit (ab 0 + 304#64) 24 ∗ ptsToUninit (ab 0 + 328#64) 8 := by
        rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 24) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hE2 : ptsToUninit (ab 0 + 344#64) 16 =
          ptsToUninit (ab 0 + 344#64) 8 ∗ ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToUninit (ab 0 + 356#64) 4 := by
        rw [ptsToUninit_add (addr := ab 0 + 344#64) (m := 8) (n := 8) (by decide),
            ptsToUninit_add (addr := (ab 0 + 344#64) + 8#64) (m := 4) (n := 4) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hE3 : ptsToUninit (ab 0 + 376#64) 32 = ptsToUninit (ab 0 + 376#64) 24 ∗ ptsToUninit (ab 0 + 400#64) 8 := by
        rw [ptsToUninit_add (addr := ab 0 + 376#64) (m := 24) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hE4 : ptsToUninit (ab 0 + 424#64) 16 =
          ptsToUninit (ab 0 + 424#64) 8 ∗ ptsToUninit (ab 0 + 432#64) 4 ∗ ptsToUninit (ab 0 + 436#64) 4 := by
        rw [ptsToUninit_add (addr := ab 0 + 424#64) (m := 8) (n := 8) (by decide),
            ptsToUninit_add (addr := (ab 0 + 424#64) + 8#64) (m := 4) (n := 4) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hE1, hE2, hE3, hE4]; sep_perm
    refine Entails.trans (by sep_perm :
      _ ⊢ (OpkHold (ab 0) optId optPk ∗
          (ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
            ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
            ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64) ∗
            ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
            ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
            ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
            ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
            ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
            ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
            ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
            ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
            ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4) ∗
          (ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile) ∗
          (ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile) ∗
          (ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs) ∗
          (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (sepConj_mono (bupd_forget_opkHold (ab 0) optId optPk)
        (Entails.trans (sepConj_mono hForgMid
          (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block kCap kPtr kpkFile hkLe hkNe)
            (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block sCap sPtr spkFile hsLe hsNe)
              (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block rCap rPtr regBs hrLe hrNe)
                (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe)) (bupd_merge _ _)))
              (bupd_merge _ _))) (bupd_merge _ _))) (bupd_merge _ _))) (bupd_merge _ _))) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 229 (by decide) _) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) (Entails.trans (AtomSep.sepConj_elim_right _ _) ?_)
    exact Entails.trans (by sep_perm)
      (run_b229_spk_err_ok m storesPtr sretPtr kPtr sPtr rPtr lPtr bPtr kCap sCap rCap lCap bCap
        spkKeyRaw.length qTail rName lName rDev st err pa6 sa6 (openatCap ∗ fsTreeOwn dqFs tree ∗ F)
        hpl_d hctx_d hrt hm hAbBnd hsret (by omega) hk63 hs63 hr63 hlLe hl63 hlNe hb63
        (Entails.trans (by sep_perm) (hErr ⟨err, hpk⟩ pa6 sa6 hPaFl hSaFl)))
  | ok spkPk =>
    dsimp only [CurvePubKeyResultOwn]
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ pad7 : List (BitVec 8),
          ⌜(ab 0 + 1232#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
          ptsToU8 (ab 0 + 1232#64) .full 0#8 ∗
          PublicKeyAt (ab 0 + 1232#64 + 1#64) .full spkPk ∗
          ptsTo (ab 0 + 1232#64 + 33#64) .full pad7) ∗ _) ?_
    refine sepExists_l fun pad7 => pure_l fun ⟨_, hpad7⟩ => ?_
    have hSplitPk := ptsTo_spk32_split (ab 0 + 1232#64) spkPk h1233Bnd32
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hSplitPk ⊢
    refine Entails.trans (by sep_perm : _ ⊢ PublicKeyAt (ab 0 + 1233#64) .full spkPk ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hSplitPk) ?_
    v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    -- Enter `B232`: carve `240..272` from `InitFrame3Gap`, store `spkPk` fields, call `try_allocate_in`.
    unfold InitFrame3Gap
    have hSplit240 : ptsToUninit (ab 0 + 240#64) 32 ⊢
        ptsToUninit (ab 0 + 240#64) 8 ∗ ptsToUninit (ab 0 + 248#64) 8 ∗
        ptsToUninit (ab 0 + 256#64) 8 ∗ ptsToUninit (ab 0 + 264#64) 8 :=
      Entails.of_eq (by
        rw [ptsToUninit_add (addr := ab 0 + 240#64) (m := 8) (n := 24) (by decide),
            ptsToUninit_add (addr := (ab 0 + 240#64) + 8#64) (m := 8) (n := 16) (by decide),
            ptsToUninit_add (addr := ((ab 0 + 240#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd])
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 240#64) 32 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hSplit240) ?_
    prog_enter; v5_ipm_do (prog_steps 34)
    -- Forget `1232..1280` → `24 + 24` uninit before `try_allocate_in(ab 0 + 1232, 64, 1, 1)`.
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU8 (ab 0 + 1232#64) .full 0#8 ∗
          ptsToU64 (ab 0 + 1233#64) .full (word64OfBytesLE spkPk.bytes.toList 0) ∗
          ptsToU32 (ab 0 + 1241#64) .full (word32OfBytesLE spkPk.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 1245#64) .full (word32OfBytesLE spkPk.bytes.toList 12) ∗
          ptsToU64 (ab 0 + 1249#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
          ptsToU64 (ab 0 + 1257#64) .full (word64OfBytesLE spkPk.bytes.toList 24) ∗
          ptsTo (ab 0 + 1265#64) .full pad7 ∗ ptsToUninit (ab 0 + 1272#64) 8) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (by
      have h := bupd_forget_1232_48_spkOk (ab 0 + 1232#64)
        (word64OfBytesLE spkPk.bytes.toList 0) (word64OfBytesLE spkPk.bytes.toList 16)
        (word64OfBytesLE spkPk.bytes.toList 24) (word32OfBytesLE spkPk.bytes.toList 8)
        (word32OfBytesLE spkPk.bytes.toList 12) pad7 hpad7
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h)) ?_
    refine @bupd_elim_l _ _ _ (MainRun1a.run_wpOps_elimBupd_call (by decide)) ?_
    have hTaOk := cli_try_allocate_in_fresh_atom_ok m (ab 0 + 1232#64) 64 1 1 pa6 sa6
      hpl.parse (cliAllLoadedCtx_to_parse hctx) hrt hm
    refine Entails.trans ?_
      (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
        (xs := [ab 0 + 1232#64, 64#64, 1#64, 1#64])
        (abi := cliTryAllocateInFreshSpec m.Heap m.Block (ab 0 + 1232#64) 64 1 1 pa6 sa6 m.mallocStackNeed)
        70 1 4 (by dsimp only [cliTryAllocateInFreshSpec]; omega) hTaOk (runSymAddr_70 pl) (by decide)
        rfl rfl (fun _ => rfl) (fun _ _ => rfl))
    dsimp only [cliTryAllocateInFreshSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 1232#64) 24 ∗ m.Heap pa6 sa6) ∗ _) ?_
    refine sepConj_mono (pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, rfl, h1232Bnd24, by decide, by decide, Or.inl rfl, by decide, by decide,
       by decide, hPaIn, hSaIn⟩ Entails.rfl) (AtomSep.sepImp_intro ?_)
    dsimp only [runWpOps]
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ newPtr : BitVec 64,
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 1 * 64 ≤ USER_VA_LIMIT ∧
            newPtr.toNat + 1 * 64 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0 + 1232#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 1232#64 + 8#64) .full 64#64 ∗
          ptsToU64 (ab 0 + 1232#64 + 16#64) .full newPtr ∗
          ptsToUninit newPtr (1 * 64) ∗ m.Block newPtr (1 * 64) ∗
          m.Heap (pa6 - mallocPhysCost (1 * 64)) (sa6 - mallocSlotsCost (1 * 64))) ∗ _) ?_
    refine sepExists_l fun spkSigBuf => pure_l fun ⟨hSigNe, _, _, hSigBnd⟩ => ?_
    simp only [Nat.one_mul, BitVec.add_assoc, BitVec.reduceAdd] at hSigBnd ⊢
    v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store)); dsimp only [wpOps]; prog_term
    simp only [show (0#64 - 1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
    -- `B233 → B234 (memcpy 64 B) → B235`.
    prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    prog_enter; v5_ipm_do (prog_steps 6)
    refine Entails.trans (by rw [← BitVec.add_assoc sPtr]; sep_perm :
      _ ⊢ ptsToUninit spkSigBuf 64 ∗
          ptsTo (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) .full spkSig ∗ _) ?_
    refine run_call_memcpy spkSigBuf (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) .full spkSig 64 _
      hpl.hrm hctx_mc hSpkEq.2.2.1 hSigBnd hSpkSigBnd (by decide)
      (by simp [ProofLib.V4.envGetList, BitVec.add_assoc]) ?_
    dsimp only [runWpOps, wpOps]; prog_term
    -- Forget `1232..1280` (`try_allocate_in` Ok) and rejoin `ptsTo sPtr .full spkFile`.
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full 0#64 ∗ ptsToU64 (ab 0 + 1240#64) .full 64#64 ∗
          ptsToU64 (ab 0 + 1248#64) .full spkSigBuf ∗ ptsToUninit (ab 0 + 1256#64) 24) ∗
        (ptsTo sPtr .full (spkFile.take 4) ∗ ptsTo (sPtr + 4#64) .full spkKeyRaw ∗
          ptsTo (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) .full spkSig) ∗ _) ?_
    rw [← hPtsSpkSplit]
    refine Entails.trans (sepConj_mono_left _ (by
      have h := bupd_forget_1232_48_tryAlloc (ab 0 + 1232#64) 0#64 64#64 spkSigBuf
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h)) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 235 (by decide) _) ?_
    exact Entails.trans (by dsimp only [Val.encodeLE, Val.as64]; rw [← BitVec.add_assoc kPtr]; sep_perm)
      (hB235 spkPk spkSigBuf hpk hSigNe hSigBnd)

/-! ## 4. Stage B Second Half (`B235 → B253`: `kem::deserialize` + `kpkSig` Copy + OPK Reloc) -/

private theorem run_b235_to_b253_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (sretPtr storesPtr spkSigBuf kPtr sPtr rPtr lPtr bPtr : BitVec 64)
    (kCap sCap rCap lCap bCap pa7 sa7 physFloor slotsFloor : Nat) (qTail : BitVec 128)
    (dqFs : Dfrac) (tree : FsTree)
    (rName bundleDir lName regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile : List (BitVec 8))
    (rDev : BitVec 8) (regId spkId kpkId : BitVec 32) (optId : Option (BitVec 32))
    (optPk : Option PublicKey) (spkPk : PublicKey) (ik : IdentityKey) (st : StoresState) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 8600 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ maxCallee)
    (hkpkSplit : splitSigned kpkFile = some (kpkId, kpkKeyRaw, kpkSig))
    (hSpkSig64 : spkSig.length = 64) (hoLt64 : opkFile.length < 2 ^ 64)
    (hOptRel : (opkFile = [] ∧ optId = none ∧ optPk = none) ∨
      (∃ opkId opkPk, opkFile ≠ [] ∧ optId = some opkId ∧ optPk = some opkPk))
    (hSpkSigNe : spkSigBuf ≠ 0#64) (_hSpkSigBnd : spkSigBuf.toNat + 64 ≤ 2 ^ 64)
    (hkLe : kpkFile.length ≤ kCap) (hk63 : kCap < 2 ^ 63) (hkNe : kPtr ≠ 0#64) (hkBnd : kPtr.toNat + kCap ≤ 2 ^ 64)
    (hsLe : spkFile.length ≤ sCap) (hs63 : sCap < 2 ^ 63) (hsNe : sPtr ≠ 0#64)
    (hrLe : regBs.length ≤ rCap) (hr63 : rCap < 2 ^ 63) (hrNe : rPtr ≠ 0#64)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hbLe : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hbNe : bPtr ≠ 0#64)
    (hPaIn : mallocPhysCost 1568 + mallocPhysCost 64 ≤ pa7)
    (hSaIn : mallocSlotsCost 1568 + mallocSlotsCost 64 ≤ sa7)
    (hPaFl : physFloor ≤ pa7 - mallocPhysCost 1568)
    (hSaFl : slotsFloor ≤ sa7 - mallocSlotsCost 1568)
    (hErr :
      (∃ err, kemPublicKeyDecode kpkKeyRaw = .error err) →
      ∀ (pa' sa' : Nat), physFloor ≤ pa' → slotsFloor ≤ sa' →
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗ F) ⊢
        retPost [])
    (hB253 :
      ∀ (kpkRaw : List (BitVec 8)) (kpkBoxPtr kpkSigBuf : BitVec 64),
        kemPublicKeyDecode kpkKeyRaw = .ok kpkRaw →
        kpkRaw.length < 2 ^ 63 → kpkBoxPtr ≠ 0#64 → kpkBoxPtr.toNat + kpkRaw.length ≤ 2 ^ 64 →
        kpkSigBuf ≠ 0#64 → kpkSigBuf.toNat + 64 ≤ 2 ^ 64 →
        (ctx ∗ OpkStageBHold (ab 0) optId optPk ∗
          ptsToU64 (ab 0 + 240#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
          ptsToU64 (ab 0 + 248#64) .full (word64OfBytesLE spkPk.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 256#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
          ptsToU64 (ab 0 + 264#64) .full (word64OfBytesLE spkPk.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗
          ptsToUninit (ab 0 + 280#64) 4 ∗
          ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
          ptsToUninit (ab 0 + 304#64) 8 ∗
          ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
          ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRaw.length) ∗
          ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
          ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
          ptsToU64 (ab 0 + 344#64) .full 64#64 ∗
          ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
          ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
          ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
          ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
          ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
          ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
          ptsToU128 (ab 0 + 608#64) .full qTail ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
          ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame4Gap (ab 0) ∗
          ptsTo spkSigBuf .full spkSig ∗ m.Block spkSigBuf 64 ∗
          ptsTo kpkSigBuf .full kpkSig ∗ m.Block kpkSigBuf 64 ∗
          (if kpkRaw.length = 0 then emp else ptsTo kpkBoxPtr .full kpkRaw ∗ m.Block kpkBoxPtr kpkRaw.length) ∗
          RawHeapBuf m.Block kCap kPtr ∗ RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗
          m.Heap (pa7 - mallocPhysCost 1568 - mallocPhysCost 64)
            (sa7 - mallocSlotsCost 1568 - mallocSlotsCost 64) ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 253
            [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
             Val.int .w64 (if optId.isSome then 1#64 else 0#64),
             Val.int .w64 (if optId.isSome then 1#64 else 0#64),
             Val.int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 12)),
             Val.int .w64 (BitVec.zeroExtend 64 kpkId),
             Val.int .w64 (ab 0 + 896#64), Val.int .w64 64#64,
             Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)]) :
    (ctx ∗ OpkHold (ab 0) optId optPk ∗
      ptsToU64 (ab 0 + 240#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
      ptsToU64 (ab 0 + 248#64) .full (word64OfBytesLE spkPk.bytes.toList 24) ∗
      ptsToU64 (ab 0 + 256#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
      ptsToU64 (ab 0 + 264#64) .full (word64OfBytesLE spkPk.bytes.toList 0) ∗
      ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 4 ∗
      ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
      ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
      ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
      ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64) ∗
      ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
      ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
      ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
      ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
      ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
      ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
      ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
      ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
      ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
      ptsToUninit (ab 0 + 9136#64) 48 ∗
      ptsToUninit (ab 0) 224 ∗ ptsToUninit (ab 0 + 480#64) 64 ∗
      ptsToUninit (ab 0 + 553#64) 55 ∗ ptsToUninit (ab 0 + 624#64) 48 ∗
      ptsToUninit (ab 0 + 704#64) 248 ∗ ptsToUninit (ab 0 + 959#64) 25 ∗
      ptsToUninit (ab 0 + 990#64) 242 ∗ ptsToUninit (ab 0 + 1280#64) 4688 ∗
      ptsToUninit (ab 0 + 6016#64) 3120 ∗ ptsToUninit (ab 0 + 9184#64) 1552 ∗
      ptsTo spkSigBuf .full spkSig ∗ m.Block spkSigBuf 64 ∗
      ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile ∗
      ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗
      ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
      ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa7 sa7 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 235
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 (BitVec.ofNat 64 opkFile.length), Val.int .w64 spkSigBuf,
         Val.int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 12)),
         Val.int .w64 (BitVec.zeroExtend 64 kpkId), Val.int .w64 (ab 0 + 896#64),
         Val.int .w64 64#64, Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)] := by
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl := cliAllLoadedCtx_to_storesDrop hctx
  have hctx_mc : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl :=
    hrm_to_memcpy hctx
  have hKpkEq := splitSigned_eq hkpkSplit
  have hKpkBnd : kPtr.toNat + kpkFile.length ≤ 2 ^ 64 := by omega
  have hKpkKey63 : kpkKeyRaw.length < 2 ^ 63 := by omega
  have hKpkKeyBnd : (kPtr + 4#64).toNat + kpkKeyRaw.length ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hKpkSigBnd : (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length).toNat + 64 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
  have h1232Bnd48 : (ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1232#64 : BitVec 64).toNat = 1232 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h1232Bnd24 : (ab 0 + 1232#64).toNat + 24 ≤ 2 ^ 64 := by omega
  have hPtsKpkSplit := ptsTo_splitSigned_parts hkpkSplit hKpkBnd
  rw [hPtsKpkSplit]
  dsimp only [runWpBlock]; prog_enter; v5_ipm_do (prog_steps 8)
  have hKemOk := deps.kem_pub_deserialize_ok (ab 0 + 1232#64) (kPtr + 4#64) .full kpkKeyRaw pa7 sa7
  refine Entails.trans ?_
    (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [ab 0 + 1232#64, kPtr + 4#64, BitVec.ofNat 64 kpkKeyRaw.length])
      (abi := kemPublicKeyDeserializeSpec m (ab 0 + 1232#64) (kPtr + 4#64) .full kpkKeyRaw pa7 sa7)
      71 8 3 (by dsimp only [kemPublicKeyDeserializeSpec]; omega) hKemOk (runSymAddr_71 pl) (by decide)
      rfl rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [kemPublicKeyDeserializeSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsTo (kPtr + 4#64) .full kpkKeyRaw ∗ m.Heap pa7 sa7) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, hKpkKey63, h1232Bnd48, hKpkKeyBnd, by omega, by omega⟩ Entails.rfl)
    (AtomSep.sepForall_intro fun _ => AtomSep.sepImp_intro ?_)
  dsimp only [runWpOps]
  cases hkem : kemPublicKeyDecode kpkKeyRaw with
  | error err =>
    dsimp only [ResultNeg2Own]
    refine Entails.trans (by sep_perm :
      _ ⊢ Protocol.DefsLayout.SignalProtocolErrorOwn m.Block (ab 0 + 1232#64) .full err ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.trans (speOwn_to_any m.Block _ .full err)
      (speAnyOwn_detach6 m.Block (ab 0 + 1232#64)))) ?_
    refine sepExists_l fun w0 => sepExists_l fun w1 => sepExists_l fun w2 =>
      sepExists_l fun w3 => sepExists_l fun w4 => sepExists_l fun w5 =>
      pure_l fun ⟨_, hw0Ne2, _⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store)); dsimp only [wpOps]; prog_term
    have hw0Add2 : (w0 + 2#64 == 0#64) = false := by
      cases hEq : (w0 + 2#64 == 0#64) with
      | false => rfl
      | true =>
        exfalso; apply hw0Ne2
        have hZ : w0 + 2#64 = 0#64 := beq_iff_eq.mp hEq
        calc w0 = (w0 + 2#64) - 2#64 := by bv_omega
          _ = 0#64 - 2#64 := by rw [hZ]
          _ = resultOkNeg2Word := by decide
    simp only [hw0Add2, Bool.not_false, ↓reduceIte]
    -- Rejoin `kpkFile`, forget `OpkHold`, `240..272`, unused slots, `spkSig` bytes, and `k,s,r,b` tails.
    have hForg240 : (ptsToU64 (ab 0 + 240#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
        ptsToU64 (ab 0 + 248#64) .full (word64OfBytesLE spkPk.bytes.toList 24) ∗
        ptsToU64 (ab 0 + 256#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
        ptsToU64 (ab 0 + 264#64) .full (word64OfBytesLE spkPk.bytes.toList 0)) ⊢
        |==> ptsToUninit (ab 0 + 240#64) 32 := by
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 240#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
              ptsToU64 (ab 0 + 248#64) .full (word64OfBytesLE spkPk.bytes.toList 24)) ∗
            (ptsToU64 (ab 0 + 256#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
              ptsToU64 (ab 0 + 264#64) .full (word64OfBytesLE spkPk.bytes.toList 0))) ?_
      refine Entails.trans (sepConj_mono (bupd_forget_u64_2 (ab 0 + 240#64) _ _)
        (bupd_forget_u64_2 (ab 0 + 256#64) _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hEq : ptsToUninit (ab 0 + 240#64) 32 =
          ptsToUninit (ab 0 + 240#64) 16 ∗ ptsToUninit (ab 0 + 256#64) 16 := by
        rw [ptsToUninit_add (addr := ab 0 + 240#64) (m := 16) (n := 16) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq hEq.symm
    have hForgMid : (ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
        ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
        ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
        ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
        ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
        ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
        ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
        ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4) ⊢
        |==> (ptsToUninit (ab 0 + 304#64) 16 ∗ ptsToUninit (ab 0 + 328#64) 8 ∗
              ptsToUninit (ab 0 + 352#64) 8 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗
              ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 ∗
              ptsToUninit (ab 0 + 424#64) 8 ∗ ptsToUninit (ab 0 + 432#64) 8) := by
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
              ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length)) ∗
            ptsToU64 (ab 0 + 328#64) .full 64#64 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
            ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
            ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
            ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
            ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
            ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (Entails.trans (sepConj_mono (bupd_forget_u64_2 (ab 0 + 304#64) _ _)
          (sepConj_mono (bupd_forget_u64 (ab 0 + 328#64) _)
            (sepConj_mono (bupd_forget_u32 (ab 0 + 356#64) _)
              (sepConj_mono (bupd_forget_u64 (ab 0 + 384#64) _)
                (sepConj_mono (bupd_forget_u64 (ab 0 + 392#64) _)
                  (sepConj_mono (bupd_forget_u64 (ab 0 + 400#64) _)
                    (sepConj_mono (bupd_forget_u64 (ab 0 + 424#64) _) (bupd_forget_u32 (ab 0 + 432#64) _))))))))
          (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))))
            (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))))
              (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))
                (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))
                  (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))
                    (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)))))))))
        (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
      have hE1 : ptsToUninit (ab 0 + 352#64) 8 = ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToUninit (ab 0 + 356#64) 4 := by
        rw [ptsToUninit_add (addr := ab 0 + 352#64) (m := 4) (n := 4) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hE2 : ptsToUninit (ab 0 + 432#64) 8 = ptsToUninit (ab 0 + 432#64) 4 ∗ ptsToUninit (ab 0 + 436#64) 4 := by
        rw [ptsToUninit_add (addr := ab 0 + 432#64) (m := 4) (n := 4) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hE1, hE2]; sep_perm
    have hSpkSigLen : spkSig.length = 64 := hSpkSig64
    refine Entails.trans (by dsimp only [Val.encodeLE, Val.as64]; rw [← BitVec.add_assoc kPtr]; sep_perm :
      _ ⊢ (ptsTo kPtr .full (kpkFile.take 4) ∗ ptsTo (kPtr + 4#64) .full kpkKeyRaw ∗
          ptsTo (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) .full kpkSig) ∗ _) ?_
    rw [← hPtsKpkSplit]
    refine Entails.trans (by sep_perm :
      _ ⊢ (OpkHold (ab 0) optId optPk ∗
          (ptsToU64 (ab 0 + 240#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
            ptsToU64 (ab 0 + 248#64) .full (word64OfBytesLE spkPk.bytes.toList 24) ∗
            ptsToU64 (ab 0 + 256#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
            ptsToU64 (ab 0 + 264#64) .full (word64OfBytesLE spkPk.bytes.toList 0)) ∗
          (ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
            ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
            ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
            ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
            ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
            ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
            ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
            ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
            ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4) ∗
          ptsTo spkSigBuf .full spkSig ∗
          (ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile) ∗
          (ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile) ∗
          (ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs) ∗
          (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (sepConj_mono (bupd_forget_opkHold (ab 0) optId optPk)
        (Entails.trans (sepConj_mono hForg240
          (Entails.trans (sepConj_mono hForgMid
            (Entails.trans (sepConj_mono (bupd_forget_bytes spkSigBuf spkSig hSpkSigLen)
              (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block kCap kPtr kpkFile hkLe hkNe)
                (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block sCap sPtr spkFile hsLe hsNe)
                  (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block rCap rPtr regBs hrLe hrNe)
                    (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe)) (bupd_merge _ _)))
                  (bupd_merge _ _))) (bupd_merge _ _))) (bupd_merge _ _))) (bupd_merge _ _)))
          (bupd_merge _ _))) (bupd_merge _ _))) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 243 (by decide) _) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) (Entails.trans (AtomSep.sepConj_elim_right _ _) ?_)
    have hPack3Gap : (ptsToUninit (ab 0) 224 ∗ ptsToUninit (ab 0 + 240#64) 32 ∗
        ptsToUninit (ab 0 + 480#64) 64 ∗ ptsToUninit (ab 0 + 553#64) 55 ∗
        ptsToUninit (ab 0 + 624#64) 48 ∗ ptsToUninit (ab 0 + 704#64) 248 ∗
        ptsToUninit (ab 0 + 959#64) 25 ∗ ptsToUninit (ab 0 + 990#64) 242 ∗
        ptsToUninit (ab 0 + 1280#64) 4688 ∗ ptsToUninit (ab 0 + 6016#64) 3120 ∗
        ptsToUninit (ab 0 + 9184#64) 1552) ⊢ InitFrame3Gap (ab 0) := by
      unfold InitFrame3Gap; sep_perm
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hPack3Gap)
        (Entails.trans (by sep_perm)
          (run_b243_kpk_err_ok m storesPtr sretPtr spkSigBuf kPtr sPtr rPtr lPtr bPtr
            kCap sCap rCap lCap bCap qTail w0 w1 w2 w3 w4 w5 rName lName rDev st
            (pa7 - mallocPhysCost 1568) (sa7 - mallocSlotsCost 1568)
            (openatCap ∗ fsTreeOwn dqFs tree ∗ F)
            hpl_d hctx_d hrt hm hAbBnd hsret (by omega) hSpkSigNe hk63 hs63 hr63 hlLe hl63 hlNe hb63
            (Entails.trans (by sep_perm)
              (hErr ⟨err, hkem⟩ (pa7 - mallocPhysCost 1568) (sa7 - mallocSlotsCost 1568) hPaFl hSaFl)))))
  | ok kpkRaw =>
    dsimp only [ResultNeg2Own, RustBoxSliceOwn]
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ pad24 : List (BitVec 8),
          ⌜(ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 ∧ 16 ≤ 40 ∧ pad24.length = 40 - 16⌝ ∗
          ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
          (∃ₛ kpkBoxPtr : BitVec 64,
            ⌜(ab 0 + 1232#64 + 8#64).toNat + 16 ≤ 2 ^ 64 ∧ kpkRaw.length < 2 ^ 63 ∧
              kpkBoxPtr ≠ 0#64 ∧ kpkBoxPtr.toNat + kpkRaw.length ≤ 2 ^ 64⌝ ∗
            ptsToU64 (ab 0 + 1232#64 + 8#64) .full kpkBoxPtr ∗
            ptsToU64 (ab 0 + 1232#64 + 8#64 + 8#64) .full (BitVec.ofNat 64 kpkRaw.length) ∗
            (if kpkRaw.length = 0 then emp
             else ptsTo kpkBoxPtr .full kpkRaw ∗ (if Dfrac.full = Dfrac.full then m.Block kpkBoxPtr kpkRaw.length else emp))) ∗
          ptsTo (ab 0 + 1232#64 + BitVec.ofNat 64 (8 + 16)) .full pad24) ∗ _) ?_
    refine sepExists_l fun pad24 => pure_l fun ⟨_, _, hpad24⟩ => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ kpkBoxPtr : BitVec 64,
          ⌜(ab 0 + 1232#64 + 8#64).toNat + 16 ≤ 2 ^ 64 ∧ kpkRaw.length < 2 ^ 63 ∧
            kpkBoxPtr ≠ 0#64 ∧ kpkBoxPtr.toNat + kpkRaw.length ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0 + 1232#64 + 8#64) .full kpkBoxPtr ∗
          ptsToU64 (ab 0 + 1232#64 + 8#64 + 8#64) .full (BitVec.ofNat 64 kpkRaw.length) ∗
          (if kpkRaw.length = 0 then emp
           else ptsTo kpkBoxPtr .full kpkRaw ∗ (if Dfrac.full = Dfrac.full then m.Block kpkBoxPtr kpkRaw.length else emp))) ∗ _) ?_
    refine sepExists_l fun kpkBoxPtr => pure_l fun ⟨_, hKpkRaw63, hKpkBoxNe, hKpkBoxBnd⟩ => ?_
    simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
    v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store)); dsimp only [wpOps]; prog_term
    simp only [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    -- Enter `B236`: forget `1232..1280` (`kemOk`) → `24 + 24`, call `try_allocate_in(ab 0 + 1232, 64, 1, 1)`.
    prog_enter; v5_ipm_do (prog_steps 7)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
          ptsToU64 (ab 0 + 1240#64) .full kpkBoxPtr ∗
          ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 kpkRaw.length) ∗
          ptsTo (ab 0 + 1256#64) .full pad24) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (by
      have h := bupd_forget_1232_48_kemOk (ab 0 + 1232#64) resultOkNeg2Word kpkBoxPtr
        (BitVec.ofNat 64 kpkRaw.length) pad24 hpad24
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h)) ?_
    refine @bupd_elim_l _ _ _ (MainRun1a.run_wpOps_elimBupd_call (by decide)) ?_
    have hTaOk := cli_try_allocate_in_fresh_atom_ok m (ab 0 + 1232#64) 64 1 1
      (pa7 - mallocPhysCost 1568) (sa7 - mallocSlotsCost 1568)
      hpl.parse (cliAllLoadedCtx_to_parse hctx) hrt hm
    refine Entails.trans ?_
      (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
        (xs := [ab 0 + 1232#64, 64#64, 1#64, 1#64])
        (abi := cliTryAllocateInFreshSpec m.Heap m.Block (ab 0 + 1232#64) 64 1 1
          (pa7 - mallocPhysCost 1568) (sa7 - mallocSlotsCost 1568) m.mallocStackNeed)
        70 1 4 (by dsimp only [cliTryAllocateInFreshSpec]; omega) hTaOk (runSymAddr_70 pl) (by decide)
        rfl rfl (fun _ => rfl) (fun _ _ => rfl))
    dsimp only [cliTryAllocateInFreshSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 1232#64) 24 ∗
          m.Heap (pa7 - mallocPhysCost 1568) (sa7 - mallocSlotsCost 1568)) ∗ _) ?_
    refine sepConj_mono (pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, rfl, h1232Bnd24, by decide, by decide, Or.inl rfl, by decide, by decide,
       by decide, by simp only [Nat.one_mul]; omega, by simp only [Nat.one_mul]; omega⟩ Entails.rfl) (AtomSep.sepImp_intro ?_)
    dsimp only [runWpOps]
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ newPtr : BitVec 64,
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 1 * 64 ≤ USER_VA_LIMIT ∧
            newPtr.toNat + 1 * 64 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (ab 0 + 1232#64) .full 0#64 ∗
          ptsToU64 (ab 0 + 1232#64 + 8#64) .full 64#64 ∗
          ptsToU64 (ab 0 + 1232#64 + 16#64) .full newPtr ∗
          ptsToUninit newPtr (1 * 64) ∗ m.Block newPtr (1 * 64) ∗
          m.Heap (pa7 - mallocPhysCost 1568 - mallocPhysCost (1 * 64))
            (sa7 - mallocSlotsCost 1568 - mallocSlotsCost (1 * 64))) ∗ _) ?_
    refine sepExists_l fun kpkSigBuf => pure_l fun ⟨hKsigNe, _, _, hKsigBnd⟩ => ?_
    simp only [Nat.one_mul, BitVec.add_assoc, BitVec.reduceAdd] at hKsigBnd ⊢
    v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store)); dsimp only [wpOps]; prog_term
    simp only [show (0#64 - 1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
    -- `B237 → B238 (memcpy 64 B) → B239`.
    prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store)); dsimp only [wpOps]; prog_term
    prog_enter; v5_ipm_do (prog_steps 7)
    refine Entails.trans (by rw [← BitVec.add_assoc kPtr]; sep_perm :
      _ ⊢ ptsToUninit kpkSigBuf 64 ∗
          ptsTo (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) .full kpkSig ∗ _) ?_
    refine run_call_memcpy kpkSigBuf (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) .full kpkSig 64 _
      hpl.hrm hctx_mc hKpkEq.2.2.1 hKsigBnd hKpkSigBnd (by decide)
      (by simp [ProofLib.V4.envGetList, BitVec.add_assoc]) ?_
    dsimp only [runWpOps, wpOps]; prog_term
    -- Rejoin `kpkFile`, carve `704..952` for `B240`, and branch on `opkFile.length == 0` in `B239`.
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo kPtr .full (kpkFile.take 4) ∗ ptsTo (kPtr + 4#64) .full kpkKeyRaw ∗
          ptsTo (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) .full kpkSig) ∗
        ptsToUninit (ab 0 + 704#64) 248 ∗ _) ?_
    rw [← hPtsKpkSplit]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (carve_704_for_stageB (ab 0)))) ?_
    prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    rcases hOptRel with ⟨hEmpty, rfl, rfl⟩ | ⟨opkId, opkPk, hNe, rfl, rfl⟩
    · -- `opkFile = []` → `B252 → B253`.
      subst hEmpty
      simp only [List.length_nil, show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
      prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
      -- Forget `1232..1280`, `304`, and `k, s, r` tails to `RawHeapBuf`; repack `OpkStageBHold none none` & `InitFrame4Gap`.
      dsimp only [OpkHold]
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToU64 (ab 0 + 1232#64) .full 0#64 ∗ ptsToU64 (ab 0 + 1240#64) .full 64#64 ∗
              ptsToU64 (ab 0 + 1248#64) .full kpkSigBuf ∗ ptsToUninit (ab 0 + 1256#64) 24) ∗
            ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
            (ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile) ∗
            (ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile) ∗
            (ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (Entails.trans (sepConj_mono (by
            have h := bupd_forget_1232_48_tryAlloc (ab 0 + 1232#64) 0#64 64#64 kpkSigBuf
            simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h)
          (Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 304#64) _)
            (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block kCap kPtr kpkFile hkLe hkNe)
              (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block sCap sPtr spkFile hsLe hsNe)
                (bupd_vecTail_to_raw m.Block rCap rPtr regBs hrLe hrNe)) (bupd_merge _ _)))
              (bupd_merge _ _))) (bupd_merge _ _))) (bupd_merge _ _))) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 253 (by decide) _) ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0) 224 ∗
            ptsToUninit (ab 0 + 480#64) 64 ∗ ptsToUninit (ab 0 + 544#64) 9 ∗ ptsToUninit (ab 0 + 553#64) 55 ∗
            ptsToUninit (ab 0 + 624#64) 48 ∗
            ptsToUninit (ab 0 + 704#64) 64 ∗ ptsToUninit (ab 0 + 774#64) 26 ∗ ptsToUninit (ab 0 + 809#64) 87 ∗
            ptsToUninit (ab 0 + 903#64) 49 ∗ ptsToUninit (ab 0 + 952#64) 7 ∗ ptsToUninit (ab 0 + 959#64) 25 ∗
            ptsToUninit (ab 0 + 984#64) 6 ∗ ptsToUninit (ab 0 + 990#64) 242 ∗
            ptsToUninit (ab 0 + 1280#64) 4688 ∗ ptsToUninit (ab 0 + 6016#64) 3120 ∗
            ptsToUninit (ab 0 + 9184#64) 1552) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (merge_frame4_gap (ab 0))) ?_
      exact Entails.trans (by dsimp only [OpkStageBHold, Val.encodeLE, Val.as64]; sep_perm)
        (hB253 kpkRaw kpkBoxPtr kpkSigBuf hkem hKpkRaw63 hKpkBoxNe hKpkBoxBnd hKsigNe hKsigBnd)
    · -- `opkFile ≠ []` → `B240 → B253`.
      have hLenPos : 0 < opkFile.length := List.length_pos_of_ne_nil hNe
      have hLenNe0 : (BitVec.ofNat 64 opkFile.length == 0#64) = false := by
        cases hEq : (BitVec.ofNat 64 opkFile.length == 0#64) with
        | false => rfl
        | true =>
          have h0 : (BitVec.ofNat 64 opkFile.length).toNat = 0 := by rw [beq_iff_eq.mp hEq]; rfl
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoLt64] at h0; omega
      simp only [hLenNe0, Bool.false_eq_true, ↓reduceIte]
      dsimp only [OpkHold]
      refine Entails.trans (by sep_perm :
        _ ⊢ (∃ₛ (b0 b1 b2 b3 b4 b5 b6 b7 b8 : BitVec 8) (w9 : BitVec 32) (h13 : BitVec 16)
              (q15 q23 : BitVec 64) (b31 : BitVec 8),
            ⌜opkPk.bytes.toList = [b0, b1, b2, b3, b4, b5, b6] ++ [b7] ++ [b8] ++
                leBytes32 w9 ++ leBytes16 h13 ++ leBytes64 q15 ++ leBytes64 q23 ++ [b31]⌝ ∗
            ptsToU32 (ab 0 + 224#64) .full (b8.zeroExtend 32) ∗
            ptsToU32 (ab 0 + 228#64) .full (b7.zeroExtend 32) ∗
            ptsToU64 (ab 0 + 232#64) .full q15 ∗
            ptsToU32 (ab 0 + 284#64) .full opkId ∗
            ptsToU64 (ab 0 + 544#64) .full q23 ∗
            ptsToU8 (ab 0 + 552#64) .full b31 ∗
            ptsTo (ab 0 + 952#64) .full [b0, b1, b2, b3, b4, b5, b6] ∗
            ptsToU32 (ab 0 + 984#64) .full w9 ∗
            ptsToU16 (ab 0 + 988#64) .full h13) ∗ _) ?_
      refine sepExists_l fun b0 => sepExists_l fun b1 => sepExists_l fun b2 => sepExists_l fun b3 =>
        sepExists_l fun b4 => sepExists_l fun b5 => sepExists_l fun b6 => sepExists_l fun b7 =>
        sepExists_l fun b8 => sepExists_l fun w9 => sepExists_l fun h13 => sepExists_l fun q15 =>
        sepExists_l fun q23 => sepExists_l fun b31 => pure_l fun hOpkEq => ?_
      -- Split `952..959` (`[b0..b6]`) for the two overlapping u32 loads at `952` and `955`!
      have hSplit952a : ptsTo (ab 0 + 952#64) .full [b0, b1, b2, b3, b4, b5, b6] =
          ptsToU32 (ab 0 + 952#64) .full (ofLe32 b0 b1 b2 b3) ∗ ptsTo (ab 0 + 956#64) .full [b4, b5, b6] := by
        dsimp only [ptsToU32]; rw [leBytes32_ofLe32]
        simpa [BitVec.add_assoc, BitVec.reduceAdd] using
          ptsTo_append (addr := ab 0 + 952#64) (dq := .full) (bs1 := [b0, b1, b2, b3]) (bs2 := [b4, b5, b6]) (by simp)
      have hSplit952b : ptsToU32 (ab 0 + 952#64) .full (ofLe32 b0 b1 b2 b3) ∗ ptsTo (ab 0 + 956#64) .full [b4, b5, b6] =
          ptsTo (ab 0 + 952#64) .full [b0, b1, b2] ∗ ptsToU32 (ab 0 + 955#64) .full (ofLe32 b3 b4 b5 b6) := by
        rw [← hSplit952a]
        dsimp only [ptsToU32]; rw [leBytes32_ofLe32]
        simpa [BitVec.add_assoc, BitVec.reduceAdd] using
          ptsTo_append (addr := ab 0 + 952#64) (dq := .full) (bs1 := [b0, b1, b2]) (bs2 := [b3, b4, b5, b6]) (by simp)
      have hSplit896 : ptsToUninit (ab 0 + 896#64) 7 ⊢
          ptsToUninit (ab 0 + 896#64) 4 ∗ ptsToUninit (ab 0 + 900#64) 3 :=
        Entails.of_eq (by
          rw [ptsToUninit_add (addr := ab 0 + 896#64) (m := 4) (n := 3) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd])
      have hSplit768 : ptsToUninit (ab 0 + 768#64) 6 ⊢
          ptsToUninit (ab 0 + 768#64) 4 ∗ ptsToUninit (ab 0 + 772#64) 2 :=
        Entails.of_eq (by
          rw [ptsToUninit_add (addr := ab 0 + 768#64) (m := 4) (n := 2) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd])
      have hSplit800 : ptsToUninit (ab 0 + 800#64) 9 ⊢
          ptsToUninit (ab 0 + 800#64) 8 ∗ ptsToUninit (ab 0 + 808#64) 1 :=
        Entails.of_eq (by
          rw [ptsToUninit_add (addr := ab 0 + 800#64) (m := 8) (n := 1) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd])
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (ab 0 + 896#64) 7 ∗ ptsToUninit (ab 0 + 768#64) 6 ∗
          ptsToUninit (ab 0 + 800#64) 9 ∗ _) ?_
      refine Entails.trans (sepConj_mono hSplit896 (sepConj_mono hSplit768 (sepConj_mono hSplit800 Entails.rfl))) ?_
      rw [hSplit952a]
      -- `B240`: first 3 ops load `952` (`ofLe32 b0 b1 b2 b3`), then re-chunk `952` to `955` for op 5 (`ofLe32 b3 b4 b5 b6`)!
      prog_enter; v5_ipm_do (prog_steps 3)
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU32 (ab 0 + 952#64) .full (ofLe32 b0 b1 b2 b3) ∗ ptsTo (ab 0 + 956#64) .full [b4, b5, b6]) ∗ _) ?_
      rw [hSplit952b]
      -- Next 14 ops through `store .w32` at `896` (`[b0, b1, b2, b3]`), then re-chunk `896..900` → `896..899 + 899..903`!
      v5_ipm_do (prog_steps 14)
      have hAsInt32 : ∀ v : BitVec 32, Val.asInt W.w32 (Val.int W.w32 v) = v := fun _ => rfl
      have hAsInt16 : ∀ v : BitVec 16, Val.asInt W.w16 (Val.int W.w16 v) = v := fun _ => rfl
      have hAsInt8 : ∀ v : BitVec 8, Val.asInt W.w8 (Val.int W.w8 v) = v := fun _ => rfl
      have hTr32 : ∀ v : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 v) = v := fun v => by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      have hTr16 : ∀ v : BitVec 16, BitVec.truncate 16 (BitVec.zeroExtend 64 v) = v := fun v => by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      have hTr8 : ∀ v : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 64 v) = v := fun v => by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      have hRe896 : (ptsToU32 (ab 0 + 896#64) .full (ofLe32 b0 b1 b2 b3) ∗ ptsToUninit (ab 0 + 900#64) 3) ⊢
          |==> (ptsTo (ab 0 + 896#64) .full [b0, b1, b2] ∗ ptsToUninit (ab 0 + 899#64) 4) := by
        have hS : ptsToU32 (ab 0 + 896#64) .full (ofLe32 b0 b1 b2 b3) =
            ptsTo (ab 0 + 896#64) .full [b0, b1, b2] ∗ ptsTo (ab 0 + 899#64) .full [b3] := by
          dsimp only [ptsToU32]; rw [leBytes32_ofLe32]
          simpa [BitVec.add_assoc, BitVec.reduceAdd] using
            ptsTo_append (addr := ab 0 + 896#64) (dq := .full) (bs1 := [b0, b1, b2]) (bs2 := [b3]) (by simp)
        rw [hS]
        refine Entails.trans (by sep_perm :
          _ ⊢ ptsTo (ab 0 + 896#64) .full [b0, b1, b2] ∗
              (ptsTo (ab 0 + 899#64) .full [b3] ∗ ptsToUninit (ab 0 + 900#64) 3)) ?_
        refine Entails.trans (sepConj_mono_right _
          (Entails.trans (sepConj_mono_left _ (bupd_forget_bytes (ab 0 + 899#64) [b3] rfl))
            (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)))) (AtomSep.bupd_frame_l _ _)
        have hEq : ptsToUninit (ab 0 + 899#64) 4 = ptsToUninit (ab 0 + 899#64) 1 ∗ ptsToUninit (ab 0 + 900#64) 3 := by
          rw [ptsToUninit_add (addr := ab 0 + 899#64) (m := 1) (n := 3) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        exact Entails.of_eq hEq.symm
      refine Entails.trans (by dsimp only [Val.encodeLE]; simp only [hAsInt32]; sep_perm :
        _ ⊢ (ptsToU32 (ab 0 + 896#64) .full (ofLe32 b0 b1 b2 b3) ∗ ptsToUninit (ab 0 + 900#64) 3) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hRe896) ?_
      refine @bupd_elim_l _ _ _ (MainRun1b.elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
      -- Finish remaining ops of `B240` → `B253`.
      v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store)); dsimp only [wpOps]; prog_term
      -- Join `896..903`, forget `544..553`, `952..959`, `984..990`, `1232..1280`, `304`, and `k,s,r` tails!
      have hJoin896 : ptsTo (ab 0 + 896#64) .full [b0, b1, b2] ∗
          ptsToU32 (ab 0 + 899#64) .full (ofLe32 b3 b4 b5 b6) =
          ptsTo (ab 0 + 896#64) .full [b0, b1, b2, b3, b4, b5, b6] := by
        dsimp only [ptsToU32]; rw [leBytes32_ofLe32]
        simpa [BitVec.add_assoc, BitVec.reduceAdd] using
          (ptsTo_append (addr := ab 0 + 896#64) (dq := .full) (bs1 := [b0, b1, b2]) (bs2 := [b3, b4, b5, b6]) (by simp)).symm
      have hForgOldOpk : (ptsToU64 (ab 0 + 544#64) .full q23 ∗ ptsToU8 (ab 0 + 552#64) .full b31 ∗
          (ptsTo (ab 0 + 952#64) .full [b0, b1, b2] ∗ ptsToU32 (ab 0 + 955#64) .full (ofLe32 b3 b4 b5 b6)) ∗
          ptsToU32 (ab 0 + 984#64) .full w9 ∗ ptsToU16 (ab 0 + 988#64) .full h13) ⊢
          |==> (ptsToUninit (ab 0 + 544#64) 9 ∗ ptsToUninit (ab 0 + 952#64) 7 ∗
                ptsToUninit (ab 0 + 984#64) 6) := by
        rw [← hSplit952b, ← hSplit952a]
        refine Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 544#64) _)
          (sepConj_mono (bupd_forget_bytes (ab 0 + 552#64) [b31] rfl)
            (sepConj_mono (bupd_forget_bytes (ab 0 + 952#64) _ rfl)
              (sepConj_mono (bupd_forget_u32 (ab 0 + 984#64) _)
                (bupd_forget_bytes (ab 0 + 988#64) (leBytes16 h13) rfl))))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
        refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
        have hE1 : ptsToUninit (ab 0 + 544#64) 9 = ptsToUninit (ab 0 + 544#64) 8 ∗ ptsToUninit (ab 0 + 552#64) 1 := by
          rw [ptsToUninit_add (addr := ab 0 + 544#64) (m := 8) (n := 1) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hE2 : ptsToUninit (ab 0 + 984#64) 6 = ptsToUninit (ab 0 + 984#64) 4 ∗ ptsToUninit (ab 0 + 988#64) 2 := by
          rw [ptsToUninit_add (addr := ab 0 + 984#64) (m := 4) (n := 2) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [hE1, hE2]; sep_perm
      have hPackOpkB :
          (ptsToU32 (ab 0 + 224#64) .full (b8.zeroExtend 32) ∗
            ptsToU32 (ab 0 + 228#64) .full (b7.zeroExtend 32) ∗
            ptsToU64 (ab 0 + 232#64) .full q15 ∗
            ptsToU32 (ab 0 + 284#64) .full opkId ∗
            ptsToU32 (ab 0 + 768#64) .full w9 ∗
            ptsToU16 (ab 0 + 772#64) .full h13 ∗
            ptsToU64 (ab 0 + 800#64) .full q23 ∗
            ptsToU8 (ab 0 + 808#64) .full b31 ∗
            ptsTo (ab 0 + 896#64) .full [b0, b1, b2, b3, b4, b5, b6]) ⊢
          OpkStageBHold (ab 0) (some opkId) (some opkPk) := by
        unfold OpkStageBHold
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ b0)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ b1)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ b2)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ b3)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ b4)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ b5)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ b6)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ b7)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ b8)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ w9)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ h13)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ q15)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ q23)
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ b31)
        exact pure_sepConj_intro_left hOpkEq Entails.rfl
      refine Entails.trans (by
          dsimp only [Val.encodeLE, Val.as64]
          simp only [hAsInt32, hAsInt16, hAsInt8, BitVec.add_assoc]
          sep_perm :
        _ ⊢ ((ptsToU64 (ab 0 + 544#64) .full q23 ∗ ptsToU8 (ab 0 + 552#64) .full b31 ∗
              (ptsTo (ab 0 + 952#64) .full [b0, b1, b2] ∗ ptsToU32 (ab 0 + 955#64) .full (ofLe32 b3 b4 b5 b6)) ∗
              ptsToU32 (ab 0 + 984#64) .full w9 ∗ ptsToU16 (ab 0 + 988#64) .full h13) ∗
            (ptsToU64 (ab 0 + 1232#64) .full 0#64 ∗ ptsToU64 (ab 0 + 1240#64) .full 64#64 ∗
              ptsToU64 (ab 0 + 1248#64) .full kpkSigBuf ∗ ptsToUninit (ab 0 + 1256#64) 24) ∗
            ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
            (ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile) ∗
            (ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile) ∗
            (ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs)) ∗
          (ptsToU32 (ab 0 + 224#64) .full (b8.zeroExtend 32) ∗
            ptsToU32 (ab 0 + 228#64) .full (b7.zeroExtend 32) ∗
            ptsToU64 (ab 0 + 232#64) .full q15 ∗
            ptsToU32 (ab 0 + 284#64) .full opkId ∗
            ptsToU32 (ab 0 + 768#64) .full w9 ∗
            ptsToU16 (ab 0 + 772#64) .full h13 ∗
            ptsToU64 (ab 0 + 800#64) .full q23 ∗
            ptsToU8 (ab 0 + 808#64) .full b31 ∗
            (ptsTo (ab 0 + 896#64) .full [b0, b1, b2] ∗
              ptsToU32 (ab 0 + 899#64) .full (ofLe32 b3 b4 b5 b6))) ∗ _) ?_
      rw [hJoin896]
      refine Entails.trans (sepConj_mono
        (Entails.trans (sepConj_mono hForgOldOpk
          (Entails.trans (sepConj_mono (by
              have h := bupd_forget_1232_48_tryAlloc (ab 0 + 1232#64) 0#64 64#64 kpkSigBuf
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h)
            (Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 304#64) _)
              (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block kCap kPtr kpkFile hkLe hkNe)
                (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block sCap sPtr spkFile hsLe hsNe)
                  (bupd_vecTail_to_raw m.Block rCap rPtr regBs hrLe hrNe)) (bupd_merge _ _)))
                (bupd_merge _ _))) (bupd_merge _ _))) (bupd_merge _ _))) (bupd_merge _ _))
        (sepConj_mono_left _ hPackOpkB)) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 253 (by decide) _) ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0) 224 ∗
            ptsToUninit (ab 0 + 480#64) 64 ∗ ptsToUninit (ab 0 + 544#64) 9 ∗ ptsToUninit (ab 0 + 553#64) 55 ∗
            ptsToUninit (ab 0 + 624#64) 48 ∗
            ptsToUninit (ab 0 + 704#64) 64 ∗ ptsToUninit (ab 0 + 774#64) 26 ∗ ptsToUninit (ab 0 + 809#64) 87 ∗
            ptsToUninit (ab 0 + 903#64) 49 ∗ ptsToUninit (ab 0 + 952#64) 7 ∗ ptsToUninit (ab 0 + 959#64) 25 ∗
            ptsToUninit (ab 0 + 984#64) 6 ∗ ptsToUninit (ab 0 + 990#64) 242 ∗
            ptsToUninit (ab 0 + 1280#64) 4688 ∗ ptsToUninit (ab 0 + 6016#64) 3120 ∗
            ptsToUninit (ab 0 + 9184#64) 1552) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (merge_frame4_gap (ab 0))) ?_
      exact Entails.trans (by sep_perm)
        (hB253 kpkRaw kpkBoxPtr kpkSigBuf hkem hKpkRaw63 hKpkBoxNe hKpkBoxBnd hKsigNe hKsigBnd)

/-! ## 5. Top Stage B Composition (`B228 → B253`) -/

/-- Phys cost of Stage B (`B228 → B253`): two 64-byte signature copies + 1568-byte Kyber pubkey. -/
@[expose] def INIT_STAGEB_PHYS : Nat :=
  mallocPhysCost 64 + mallocPhysCost 1568 + mallocPhysCost 64

/-- Slots cost of Stage B (`B228 → B253`). -/
@[expose] def INIT_STAGEB_SLOTS : Nat :=
  mallocSlotsCost 64 + mallocSlotsCost 1568 + mallocSlotsCost 64

/-- Full Stage B (`B228 → B253`): deserializes `spkKeyRaw` and `kpkKeyRaw`, copies both 64-byte
signatures into fresh heap buffers, relocates `OpkHold` into `OpkStageBHold`, and either unwinds
cleanly on deserialize error or reaches `B253`. -/
theorem run_b228_to_b253_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hpkDeser : ∀ sretPtr slicePtr dqSlice bs,
      AtomSep.AbiCallOk onExit (pl.symAddr ExtDepsProtocolLayout.publicKeyDeserializeSym) ctx
        (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs))
    (sretPtr storesPtr kPtr sPtr rPtr lPtr bPtr : BitVec 64)
    (kCap sCap rCap lCap bCap pa6 sa6 physFloor slotsFloor : Nat) (qTail : BitVec 128)
    (dqFs : Dfrac) (tree : FsTree)
    (rName bundleDir lName regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile : List (BitVec 8))
    (rDev : BitVec 8) (regId spkId kpkId : BitVec 32) (optId : Option (BitVec 32))
    (optPk : Option PublicKey) (ik : IdentityKey) (st : StoresState) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 8600 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ maxCallee)
    (hspkSplit : splitSigned spkFile = some (spkId, spkKeyRaw, spkSig))
    (hkpkSplit : splitSigned kpkFile = some (kpkId, kpkKeyRaw, kpkSig))
    (hOptRel : (opkFile = [] ∧ optId = none ∧ optPk = none) ∨
      (∃ opkId opkPk, opkFile ≠ [] ∧ optId = some opkId ∧ optPk = some opkPk))
    (hoLt64 : opkFile.length < 2 ^ 64)
    (hkLe : kpkFile.length ≤ kCap) (hk63 : kCap < 2 ^ 63) (hkNe : kPtr ≠ 0#64) (hkBnd : kPtr.toNat + kCap ≤ 2 ^ 64)
    (hsLe : spkFile.length ≤ sCap) (hs63 : sCap < 2 ^ 63) (hsNe : sPtr ≠ 0#64) (hsBnd : sPtr.toNat + sCap ≤ 2 ^ 64)
    (hrLe : regBs.length ≤ rCap) (hr63 : rCap < 2 ^ 63) (hrNe : rPtr ≠ 0#64)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hbLe : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hbNe : bPtr ≠ 0#64)
    (hPaIn : INIT_STAGEB_PHYS ≤ pa6) (hSaIn : INIT_STAGEB_SLOTS ≤ sa6)
    (hPaFl : physFloor ≤ pa6 - INIT_STAGEB_PHYS) (hSaFl : slotsFloor ≤ sa6 - INIT_STAGEB_SLOTS)
    (hErr :
      ((∃ err, PublicKey.deserialize spkKeyRaw = .error err) ∨
       ((∃ spkPk, PublicKey.deserialize spkKeyRaw = .ok spkPk) ∧
        (∃ err, kemPublicKeyDecode kpkKeyRaw = .error err))) →
      ∀ (pa' sa' : Nat), physFloor ≤ pa' → slotsFloor ≤ sa' →
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗ F) ⊢
        retPost [])
    (hB253 :
      ∀ (spkPk : PublicKey) (kpkRaw : List (BitVec 8)) (spkSigBuf kpkBoxPtr kpkSigBuf : BitVec 64),
        PublicKey.deserialize spkKeyRaw = .ok spkPk →
        kemPublicKeyDecode kpkKeyRaw = .ok kpkRaw →
        spkSigBuf ≠ 0#64 → spkSigBuf.toNat + 64 ≤ 2 ^ 64 →
        kpkRaw.length < 2 ^ 63 → kpkBoxPtr ≠ 0#64 → kpkBoxPtr.toNat + kpkRaw.length ≤ 2 ^ 64 →
        kpkSigBuf ≠ 0#64 → kpkSigBuf.toNat + 64 ≤ 2 ^ 64 →
        (ctx ∗ OpkStageBHold (ab 0) optId optPk ∗
          ptsToU64 (ab 0 + 240#64) .full (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 8)) ∗
          ptsToU64 (ab 0 + 248#64) .full (word64OfBytesLE spkPk.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 256#64) .full (word64OfBytesLE spkPk.bytes.toList 16) ∗
          ptsToU64 (ab 0 + 264#64) .full (word64OfBytesLE spkPk.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 272#64) .full spkSigBuf ∗
          ptsToUninit (ab 0 + 280#64) 4 ∗
          ptsToU64 (ab 0 + 288#64) .full 64#64 ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
          ptsToUninit (ab 0 + 304#64) 8 ∗
          ptsToU64 (ab 0 + 312#64) .full kpkSigBuf ∗
          ptsToU64 (ab 0 + 320#64) .full (BitVec.ofNat 64 kpkRaw.length) ∗
          ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
          ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
          ptsToU64 (ab 0 + 344#64) .full 64#64 ∗
          ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
          ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
          ptsToU64 (ab 0 + 376#64) .full kpkBoxPtr ∗
          ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
          ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
          ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
          ptsToU128 (ab 0 + 608#64) .full qTail ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
          ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame4Gap (ab 0) ∗
          ptsTo spkSigBuf .full spkSig ∗ m.Block spkSigBuf 64 ∗
          ptsTo kpkSigBuf .full kpkSig ∗ m.Block kpkSigBuf 64 ∗
          (if kpkRaw.length = 0 then emp else ptsTo kpkBoxPtr .full kpkRaw ∗ m.Block kpkBoxPtr kpkRaw.length) ∗
          RawHeapBuf m.Block kCap kPtr ∗ RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗
          m.Heap (pa6 - INIT_STAGEB_PHYS) (sa6 - INIT_STAGEB_SLOTS) ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 253
            [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
             Val.int .w64 (if optId.isSome then 1#64 else 0#64),
             Val.int .w64 (if optId.isSome then 1#64 else 0#64),
             Val.int .w64 (BitVec.zeroExtend 64 (word32OfBytesLE spkPk.bytes.toList 12)),
             Val.int .w64 (BitVec.zeroExtend 64 kpkId),
             Val.int .w64 (ab 0 + 896#64), Val.int .w64 64#64,
             Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)]) :
    (ctx ∗ OpkHold (ab 0) optId optPk ∗
      ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 4 ∗
      ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
      ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
      ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
      ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64) ∗
      ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
      ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
      ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
      ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
      ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
      ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
      ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
      ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
      ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
      ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame3Gap (ab 0) ∗
      ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile ∗
      ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗
      ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
      ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa6 sa6 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 228
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 (BitVec.ofNat 64 opkFile.length),
         Val.int .w64 (BitVec.ofNat 64 spkKeyRaw.length),
         Val.int .w64 (BitVec.zeroExtend 64 kpkId),
         Val.int .w64 (ab 0 + 896#64), Val.int .w64 64#64,
         Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)] := by
  dsimp only [INIT_STAGEB_PHYS, INIT_STAGEB_SLOTS] at hPaIn hSaIn hPaFl hSaFl hB253
  refine run_b228_to_b235_ok m hpkDeser sretPtr storesPtr kPtr sPtr rPtr lPtr bPtr
    kCap sCap rCap lCap bCap pa6 sa6 physFloor slotsFloor qTail dqFs tree
    rName bundleDir lName regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw opkFile
    rDev regId spkId kpkId optId optPk ik st F
    hpl hctx hrt hm hAb hsret hStack hspkSplit hkLe hk63 hkNe hsLe hs63 hsNe hsBnd
    hrLe hr63 hrNe hlLe hl63 hlNe hbLe hb63 hbNe (by omega) (by omega) (by omega) (by omega)
    (fun hE => hErr (Or.inl hE)) ?_
  intro spkPk spkSigBuf hspkOk hSigNe hSigBnd
  refine run_b235_to_b253_ok m deps sretPtr storesPtr spkSigBuf kPtr sPtr rPtr lPtr bPtr
    kCap sCap rCap lCap bCap (pa6 - mallocPhysCost 64) (sa6 - mallocSlotsCost 64)
    physFloor slotsFloor qTail dqFs tree
    rName bundleDir lName regBs spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile
    rDev regId spkId kpkId optId optPk spkPk ik st F
    hpl hctx hrt hm hAb hsret hStack hkpkSplit (splitSigned_eq hspkSplit).2.2.1 hoLt64 hOptRel hSigNe hSigBnd
    hkLe hk63 hkNe hkBnd hsLe hs63 hsNe hrLe hr63 hrNe hlLe hl63 hlNe hbLe hb63 hbNe
    (by omega) (by omega) (by omega) (by omega)
    (fun hE => hErr (Or.inr ⟨⟨spkPk, hspkOk⟩, hE⟩)) ?_
  intro kpkRaw kpkBoxPtr kpkSigBuf hkemOk hKpkRaw63 hKpkBoxNe hKpkBoxBnd hKsigNe hKsigBnd
  have hSubP : pa6 - mallocPhysCost 64 - mallocPhysCost 1568 - mallocPhysCost 64 =
      pa6 - (mallocPhysCost 64 + mallocPhysCost 1568 + mallocPhysCost 64) := by omega
  have hSubS : sa6 - mallocSlotsCost 64 - mallocSlotsCost 1568 - mallocSlotsCost 64 =
      sa6 - (mallocSlotsCost 64 + mallocSlotsCost 1568 + mallocSlotsCost 64) := by omega
  rw [hSubP, hSubS]
  exact hB253 spkPk kpkRaw spkSigBuf kpkBoxPtr kpkSigBuf hspkOk hkemOk
    hSigNe hSigBnd hKpkRaw63 hKpkBoxNe hKpkBoxBnd hKsigNe hKsigBnd

end LibsignalBinary.Proofs.Cli.MainRunInit4
