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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseFmt2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5KemPubDeserDecomp
import GeneratedLean.VDec.CliV5KemPubSerDecomp
import GeneratedLean.VDec.CliV5HandshakeKemPubSerDecomp

/-!
# `libsignal_protocol::kem::Key<Public>` Serde, `stores::decimal`, & `stores::path` (`Cli.ParseFmt1`)

Proves `0-sorry` layout-independent contracts for `LibsignalBinary`:
1. `kem_public_key_deserialize_code_ok` & `kem_public_key_deserialize_atom_ok` (`63i`),
2. `kem_public_key_serialize_code_ok`, `kem_public_key_serialize_cli_atom_ok`, &
   `kem_public_key_serialize_handshake_atom_ok` (`36i` each),
3. `stores_decimal_*` (`48i`) and `stores_path_*` (`73i`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseFmt1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk MachineRegs SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit ptsTo_append ptsToUninit_zero
  ptsToUninit_add bupd_intro sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ABI.V2 (CallSig FnSpecAt atomVeneersLoaded_of_noVeneers)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustAllocSym
)
open CryptoGames.LibsignalSession (SignalProtocolError)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
  rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (CliAllocIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word speTagBaseWord isSpeCopyTag SpeMatchesModel
  SignalProtocolErrorValOwn SignalProtocolErrorOwn ResultNeg2Own RustBoxSliceOwn
)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  kemPublicKeyLengthSym kemPublicKeyLengthSpec kemPublicKeyDecode normKyberKey
  CliParsePlacement CliParseLoadedCtx CliParseExtDeps
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  BoxSliceRegsOwn decimalSpec
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresLoadedCtx
)
open LibsignalBinary.Proofs.Cli.ParseFmt2 (
  decimalAtom cliDoReserveAtom cliFinishGrowAtom
  max_malloc_req_lt_pow63 ofNat64_ne_zero
)
open LibsignalBinary.Generated.Cli (
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
)
open GeneratedLean.VDec.CliV5KemPubDeserDecomp (
  cliKemPubDeser_ccTable cliKemPubDeser_hints cliKemPubDeser_l2 cliKemPubDeser_lowerSoundWith
)
open GeneratedLean.VDec.CliV5KemPubSerDecomp (
  cliKemPubSer_ccTable cliKemPubSer_hints cliKemPubSer_l2 cliKemPubSer_lowerSoundWith
)
open GeneratedLean.VDec.CliV5HandshakeKemPubSerDecomp (
  cliHandshakeKemPubSer_hints cliHandshakeKemPubSer_l2 cliHandshakeKemPubSer_lowerSoundWith
)

abbrev cliKemPubDeserializeAtom := rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom
abbrev cliKemPubSerializeAtom := rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCs1I412x8Eqqt_13libsignal_cliAtom
abbrev handshakeKemPubSerializeAtom := rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
abbrev pathAtom := rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom

theorem exists_eq_of_ne {p : BitVec 64} (_ : p ≠ 0#64) : ∃ q, p = q := ⟨p, rfl⟩

/-! ## 1. `<kem::Key<Public>>::deserialize` (`cliKemPubDeserializeAtom`, `63i`) -/

@[simp] theorem normKyberKey_eq_spec : normKyberKey = Cli.Spec.normKyberKey := rfl

theorem kemPublicKeyDecode_spec_normKyberKey (bs : List (BitVec 8)) :
    (match kemPublicKeyDecode bs with
     | .ok raw => some (8#8 :: raw)
     | .error _ => none) = Cli.Spec.normKyberKey bs :=
  ParseDefs.kemPublicKeyDecode_normKyberKey bs

@[expose] def kemPublicKeyDeserializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      mallocPhysCost 1568 ≤ physAvail ∧ mallocSlotsCost 1568 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ResultNeg2Own m.Block 16 (RustBoxSliceOwn m.Block) sretPtr .full (kemPublicKeyDecode bs) ∗
    ptsTo slicePtr dqSlice bs ∗
    m.Heap (physAvail - mallocPhysCost 1568) (slotsAvail - mallocSlotsCost 1568)

#derive_abi_frames kemPublicKeyDeserializeSpec

private def mkMallocngCliAlloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpl_rt : RuntimePlacement pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : CliAllocIface onExit pl ctx :=
  CliAllocIface.ofMallocng m m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) m.freeStackNeed
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl_rt hrt hm)
    (fun ptr bs oldReq pa sa => rust_realloc_in_runtime_ctx m ptr bs oldReq pa sa hpl_rt hrt hm)
    (fun ptr req pa sa => rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl_rt hrt hm)

@[expose] def unifiedKemPublicKeyDeserializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + A.allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      A.allocPhys 1568 ≤ physAvail ∧ A.allocSlots 1568 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ ptsTo slicePtr dqSlice bs ∗ A.Heap physAvail slotsAvail
  post := fun _ _ =>
    ResultNeg2Own A.Block 16 (RustBoxSliceOwn A.Block) sretPtr .full (kemPublicKeyDecode bs) ∗
    ptsTo slicePtr dqSlice bs ∗
    A.Heap (physAvail - A.allocPhys 1568) (slotsAvail - A.allocSlots 1568)

private theorem pack_spe_copy_err (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (tag : Nat) (err : SignalProtocolError) (payload40 : List (BitVec 8))
    (hp48 : p.toNat + 48 ≤ 2 ^ 64) (hcopy : isSpeCopyTag tag = true)
    (hmatch : SpeMatchesModel (.copy tag payload40) err) (hlen : payload40.length = 40) :
    (ptsToU64 p .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (p + 8#64) .full payload40) ⊢
    SignalProtocolErrorOwn block p .full err := by
  dsimp only [SignalProtocolErrorOwn]
  refine Entails.trans ?_ (sepExists_intro _ (.copy tag payload40))
  dsimp only [SignalProtocolErrorValOwn]
  exact pure_sepConj_intro_left hmatch (pure_sepConj_intro_left ⟨hp48, hcopy, hlen⟩ Entails.rfl)

private theorem spe_match_noKeyType (pl40 : List (BitVec 8)) :
    SpeMatchesModel (.copy 7 pl40) .noKeyTypeIdentifier := fun _ h => by cases h

private theorem spe_match_badKeyLen (n : Nat) (pl40 : List (BitVec 8)) :
    SpeMatchesModel (.copy 33 pl40) (.badKeyLength n) := fun _ h => by cases h

private theorem spe_match_badKeyType (b : BitVec 8) (pl40 : List (BitVec 8)) :
    SpeMatchesModel (.copy 31 pl40) (.badKeyType b) := fun _ h => by cases h

private theorem zext64_trunc8 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by revert b; decide

private theorem byte_eq_of_zext32_eq8 {b : BitVec 8}
    (h : BitVec.zeroExtend 32 b = BitVec.truncate 32 8#64) : b = 8#8 := by
  revert b h; decide

private abbrev regsOfGpr : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | _ => default

private abbrev gprPre (spec : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  spec.pre (regsOfGpr xs)

private abbrev gprPost (spec : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  spec.post (regsOfGpr xs) (regsOfGpr rs)

private theorem stackOf_self_of_not_mem {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ccTable : CallConvTable Arm64Loc} {entrySym : SymId} {entryStack : Nat}
    (callees : List (Arm64ExtCallee onExit ctx ccTable .sysv))
    (hNot : entrySym ∉ callees.map (·.sym)) :
    Arm64ExtCallee.stackOf entrySym entryStack callees entrySym = entryStack := by
  induction callees with
  | nil => simp [Arm64ExtCallee.stackOf]
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hNot
    simp only [Arm64ExtCallee.stackOf, List.foldr_cons, beq_eq_false_iff_ne.mpr hNot.1,
      Bool.false_eq_true, ↓reduceIte]
    exact ih hNot.2

private theorem symAddrOf_self_of_not_mem {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {ccTable : CallConvTable Arm64Loc} {entrySym : SymId} {entryAddr : BitVec 64}
    {extraSymAddr : SymId → BitVec 64}
    (callees : List (Arm64ExtCallee onExit ctx ccTable .sysv))
    (hNot : entrySym ∉ callees.map (·.sym)) :
    Arm64ExtCallee.symAddrOf entrySym entryAddr callees extraSymAddr entrySym = entryAddr := by
  induction callees with
  | nil => simp [Arm64ExtCallee.symAddrOf]
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hNot
    simp only [Arm64ExtCallee.symAddrOf, List.foldr_cons, beq_eq_false_iff_ne.mpr hNot.1,
      Bool.false_eq_true, ↓reduceIte]
    exact ih hNot.2

private theorem abiCallOk_of_midFn_ext_extra
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc}
    (sym : SymId) (ccId : CallConvId) (nArgs nRets : Nat)
    {entryAddr : BitVec 64} {abiSpec : AbiSpec} {abPred : (AllocaId → BitVec 64) → Prop}
    (fn : V4Fn) (callees : List (Arm64ExtCallee onExit ctx ccTable .sysv))
    (extraSymAddr : SymId → BitVec 64)
    (entryStack : Nat)
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb') ⊢ abiSpec.post rb rb')
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr →
      envCtx.callsInd = (fun _ _ _ => False) →
      envCtx.callConvs = ccTable →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ccTable.lookup cId = some c →
        callConvToCallSig? c (Arm64ExtCallee.stackOf sym entryStack callees s) .sysv = some sig →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit
          (Arm64ExtCallee.symAddrOf sym entryAddr callees extraSymAddr s)
          (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit entryAddr ctx envCtx
        (aapcs64CallConv nArgs nRets 0 0 false) entryStack .sysv abPred fn)
    (hWp : ∀ xs : List (BitVec 64), xs.length = nArgs → (ctx ∗ preFn xs) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf sym ccId fn abPred)
        (Arm64ExtCallee.envCtxOf sym entryAddr callees extraSymAddr)
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId
        (xs.map (Val.int .w64)) (fun rets => matchGprList nRets rets (postFn xs)))
    (hEntryCc : ccTable.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false) := by decide)
    (hStack : entryStack ≤ abiSpec.stackNeed := by first | exact Nat.le_refl _ | omega)
    (hNodup : (callees.map (·.sym)).Nodup := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn : sym ∉ callees.map (·.sym) := by
      dsimp only [List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    AbiCallOk onExit entryAddr ctx abiSpec .sysv := by
  have hLinked := arm64ProgLinked_midFn_ext (extraSymAddr := extraSymAddr) hEntryCc hNodup hSelfNotIn hLower
  have hRes := abiCallOk_of_wpProgCall_gpr hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by rw [stackOf_self_of_not_mem callees hSelfNotIn]; exact hStack)
    preFn postFn hPre hPost hWp hA hR
  simpa [Arm64ExtCallee.envCtxOf_symAddr, symAddrOf_self_of_not_mem callees hSelfNotIn] using hRes

private theorem entails_pull_pure {φ : Prop} {C P Q : SepProp} [SepPersistent C]
    (h : φ → P ⊢ Q) : (C ∗ (⌜φ⌝ ∗ P)) ⊢ Q :=
  Entails.trans (by sep_cancel) (AtomSep.pure_sepConj_elim_left h)

private theorem abiCallOk_of_init_sret {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr : BitVec 64) (len : Nat) (sn : Nat)
    (P : MachineRegs → SepProp) (Q : MachineRegs → MachineRegs → SepProp)
    (h : ∀ initBs : List (BitVec 8), initBs.length = len →
      AbiCallOk onExit entry ctx
        { stackNeed := sn
          pre := fun rb => ptsTo sretPtr .full initBs ∗ P rb
          post := Q }) :
    AbiCallOk onExit entry ctx
      { stackNeed := sn
        pre := fun rb => ptsToUninit sretPtr len ∗ P rb
        post := Q } := by
  intro rb n halign hsp; dsimp only
  refine AtomSep.Reaches.mono_pre
    (P' := ptsToUninit sretPtr len ∗ (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp n ∗ P rb))
    (by sep_perm) ?_
  refine AtomSep.Reaches.materialize_uninit sretPtr len fun initBs hlen => ?_
  exact AtomSep.Reaches.mono_pre (by dsimp only; sep_perm) (h initBs hlen rb n halign hsp)

private theorem ptsTo_split_prefix_len {addr : BitVec 64} {bs : List (BitVec 8)} {k n : Nat}
    (hlen : bs.length = n) (hkn : k ≤ n) (hn : n ≤ 2 ^ 64) :
    ptsTo addr .full bs =
      (ptsTo addr .full (bs.take k) ∗ ptsTo (addr + BitVec.ofNat 64 k) .full (bs.drop k)) := by
  conv_lhs => rw [← List.take_append_drop k bs]
  rw [ptsTo_append (by simp; omega), List.length_take_of_le (by omega)]

private theorem leBytes64_word64_8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    leBytes64 (BitVec.ofNat 64 (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat +
      2 ^ 24 * b3.toNat + 2 ^ 32 * b4.toNat + 2 ^ 40 * b5.toNat +
      2 ^ 48 * b6.toNat + 2 ^ 56 * b7.toNat)) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  have h4 := b4.isLt; have h5 := b5.isLt; have h6 := b6.isLt; have h7 := b7.isLt
  simp only [leBytes64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]; omega)

private theorem ptsTo_eq_ptsToU64_of_len8 {addr : BitVec 64} {bs : List (BitVec 8)}
    (h : bs.length = 8) :
    ∃ w : BitVec 64, ptsTo addr .full bs = ptsToU64 addr .full w := by
  match bs with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    exact ⟨_, by dsimp only [ptsToU64]; rw [leBytes64_word64_8]⟩

private theorem ptsTo_eq_ptsToU8_of_len1 {addr : BitVec 64} {bs : List (BitVec 8)}
    (h : bs.length = 1) :
    ∃ b : BitVec 8, ptsTo addr .full bs = AtomSep.ptsToU8 addr .full b := by
  match bs with
  | [b] => exact ⟨b, rfl⟩

private theorem ctx_entails_atomVeneers {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement}
    (hno_ven : ∀ id off, pl.veneerAt id off = none) :
    ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl :=
  Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hno_ven atom.id))

attribute [local irreducible] ResultNeg2Own SignalProtocolErrorOwn RustBoxSliceOwn

set_option maxHeartbeats 400000 in
theorem kem_public_key_deserialize_code_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (h1568 : 1568 ≤ A.maxReq)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cliKemPubDeserializeAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hklen : AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec) :
    AbiCallOk onExit (pl.atomAddr cliKemPubDeserializeAtom.id) ctx
      (unifiedKemPublicKeyDeserializeSpec A sretPtr slicePtr dqSlice bs physAvail slotsAvail) := by
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl_rt hrt
  have halloc := A.alloc_ok physAvail slotsAvail
  have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSlice (bs.drop 1)) :=
    AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqSlice (bs.drop 1) hsym_mc)
  have hheap_drop := A.Heap_mono (pa' := physAvail - A.allocPhys 1568)
    (sa' := slotsAvail - A.allocSlots 1568) (Nat.sub_le _ _) (Nat.sub_le _ _)
  let callees : List (Arm64ExtCallee onExit ctx cliKemPubDeser_ccTable .sysv) := [
    Arm64ExtCallee.ofAbiCallOk 0 1 0 1 (pl.symAddr kemPublicKeyLengthSym)
      (gprPre kemPublicKeyLengthSpec) (gprPost kemPublicKeyLengthSpec)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hklen,
    Arm64ExtCallee.ofAbiCallOk 1 2 0 0 (pl.symAddr rustNoAllocShimSym)
      (gprPre VerifiedLibraries.RustStd.rustNoAllocShimSpec)
      (gprPost VerifiedLibraries.RustStd.rustNoAllocShimSpec)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim,
    Arm64ExtCallee.ofAbiCallOk 2 3 2 1 (pl.symAddr rustAllocSym)
      (gprPre (LibsignalBinary.Proofs.Common.AllocIfaceDefs.unifiedRdlAllocSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots physAvail slotsAvail A.allocStackNeed))
      (gprPost (LibsignalBinary.Proofs.Common.AllocIfaceDefs.unifiedRdlAllocSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots physAvail slotsAvail A.allocStackNeed))
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc,
    Arm64ExtCallee.ofAbiCallOk 3 4 3 1 (pl.symAddr "memcpy")
      (gprPre (memcpyUninitSpec dqSlice (bs.drop 1)))
      (gprPost (memcpyUninitSpec dqSlice (bs.drop 1)))
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmc
  ]
  let extraSym : SymId → BitVec 64 := fun
    | 4 => pl.resolveTarget (.atom { unit := "libsignal_cli", idx := 134 } 0) 0
    | 5 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
    | 6 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc5alloc18handle_alloc_error"
    | _ => 0#64
  refine AbiCallOk.conseq
    (spec := {
      stackNeed := 48 + A.allocStackNeed
      pre := fun rb => ptsToUninit sretPtr 48 ∗
        (⌜rb.x0 = sretPtr ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
          bs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
          A.allocPhys 1568 ≤ physAvail ∧ A.allocSlots 1568 ≤ slotsAvail⌝ ∗
         ptsTo slicePtr dqSlice bs ∗ A.Heap physAvail slotsAvail)
      post := (unifiedKemPublicKeyDeserializeSpec A sretPtr slicePtr dqSlice bs physAvail slotsAvail).post })
    (Nat.le_refl _) (fun rb => by dsimp only [unifiedKemPublicKeyDeserializeSpec]; sep_perm)
    (fun _ _ => Entails.rfl) ?_
  refine abiCallOk_of_init_sret sretPtr 48 (48 + A.allocStackNeed) _ _ fun initBs hinitBs => ?_
  refine abiCallOk_of_midFn_ext_extra 9 0 3 1 cliKemPubDeser_l2 callees extraSym
    (48 + A.allocStackNeed)
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = sretPtr ∧ x1 = slicePtr ∧ x2 = BitVec.ofNat 64 bs.length ∧
          bs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
          A.allocPhys 1568 ≤ physAvail ∧ A.allocSlots 1568 ≤ slotsAvail⌝ ∗
        ptsTo sretPtr .full initBs ∗ ptsTo slicePtr dqSlice bs ∗ A.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (gprPost (unifiedKemPublicKeyDeserializeSpec A sretPtr slicePtr dqSlice bs physAvail slotsAvail))
    (fun rb => by simp only [aapcs64GprVals]; sep_perm) (fun _ _ => Entails.rfl)
    (fun envCtx hSym hInd hConv hEnvCalls => by
      have hLow := cliKemPubDeser_lowerSoundWith onExit pl ctx envCtx A.allocStackNeed
        (fun d => Arm64ExtCallee.stackOf 9 (48 + A.allocStackNeed) callees d.sym)
        hcode (ctx_entails_atomVeneers hno_ven)
        (by
          intro d hd
          simp only [cliKemPubDeser_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
              kemPublicKeyLengthSpec, memcpyUninitSpec, VerifiedLibraries.RustStd.rustNoAllocShimSpec,
              LibsignalBinary.Proofs.Common.AllocIfaceDefs.unifiedRdlAllocSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [cliKemPubDeser_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Arm64ExtCallee.symAddrOf, callees, extraSym, Arm64ExtCallee.ofAbiCallOk,
              LinkPlacement.isUndefWeakTarget, kemPublicKeyLengthSym, rustNoAllocShimSym, rustAllocSym]))
        (by
          intro d hd
          simp only [cliKemPubDeser_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl
          simp only [hSym, Arm64ExtCallee.symAddrOf, callees, extraSym, Arm64ExtCallee.ofAbiCallOk]
          rfl)
      exact hLow)
    (fun xs hLen => by
      match xs with
      | [x0, x1, x2] =>
        dsimp only [gprPost, regsOfGpr, unifiedKemPublicKeyDeserializeSpec]
        refine entails_pull_pure
          fun ⟨hx0, hx1, hx2, hlen63, hsret48, hslice_bnd, hphys, hslots⟩ => ?_
        subst x0 x1 x2
        prog_inline; intro ab _
        cases bs with
        | nil =>
          dsimp only [kemPublicKeyDecode, List.length_nil]
          rw [ptsTo_split_prefix_len hinitBs (k := 8) (by decide) (by decide)]
          obtain ⟨w0, hw0⟩ := ptsTo_eq_ptsToU64_of_len8 (addr := sretPtr) (bs := initBs.take 8) (by simp [hinitBs])
          rw [hw0]
          prog_steps_block
          prog_enter; prog_steps_block
          have htag7 : (0x8000000000000007#64 : BitVec 64) = speTagBaseWord + 7#64 := by decide
          have hspe := pack_spe_copy_err A.Block sretPtr 7 .noKeyTypeIdentifier (initBs.drop 8) hsret48
            (by decide) (spe_match_noKeyType _) (by simp [hinitBs])
          unfold ResultNeg2Own; dsimp only [gprPost, matchGprList, ptsToU64] at hspe ⊢
          rw [← htag7] at hspe
          sep_rw [hspe]; sep_rw [hheap_drop]; sep_cancel
        | cons b0 rest =>
          have hlen64 : (b0 :: rest).length < 2 ^ 64 := by omega
          have hx2_ne0 : BitVec.ofNat 64 (b0 :: rest).length ≠ 0#64 := ofNat64_ne_zero (by simp) hlen64
          have hcons : ptsTo slicePtr dqSlice (b0 :: rest) =
              (ptsTo slicePtr dqSlice [b0] ∗ ptsTo (slicePtr + 1#64) dqSlice rest) := by
            change ptsTo slicePtr dqSlice ([b0] ++ rest) = _
            rw [ptsTo_append (by simp at hslice_bnd ⊢; omega)]; rfl
          rw [hcons]
          prog_steps_block
          prog_branch
          prog_enter
          by_cases hb0 : b0 = 8#8
          · subst hb0
            by_cases h1569 : (8#8 :: rest).length = 1569
            · have hrest_len : rest.length = 1568 := by simp at h1569; omega
              have hdec : kemPublicKeyDecode (8#8 :: rest) = .ok rest := by
                simp [kemPublicKeyDecode, hrest_len]
              rw [hdec]
              rw [ptsTo_split_prefix_len hinitBs (k := 8) (by decide) (by decide),
                  ptsTo_split_prefix_len (by simp [hinitBs] : (initBs.drop 8).length = 40) (k := 8) (by decide) (by decide),
                  ptsTo_split_prefix_len (by simp [hinitBs] : ((initBs.drop 8).drop 8).length = 32) (k := 8) (by decide) (by decide)]
              simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
              obtain ⟨w0, hw0⟩ := ptsTo_eq_ptsToU64_of_len8 (addr := sretPtr) (bs := initBs.take 8) (by simp [hinitBs])
              obtain ⟨w1, hw1⟩ := ptsTo_eq_ptsToU64_of_len8 (addr := sretPtr + 8#64) (bs := (initBs.drop 8).take 8) (by simp [hinitBs])
              obtain ⟨w2, hw2⟩ := ptsTo_eq_ptsToU64_of_len8 (addr := sretPtr + 16#64) (bs := ((initBs.drop 8).drop 8).take 8) (by simp [hinitBs])
              rw [hw0, hw1, hw2]
              prog_steps_block; prog_branch
              prog_enter; prog_steps_block
              prog_ext_call! => hk
              refine AtomSep.pure_sepConj_elim_left fun hkret => ?_
              dsimp only [regsOfGpr] at hkret
              rw [hkret, h1569]
              prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block
              prog_enter
              prog_ext_call! => _
              prog_steps_block
              prog_ext_call! => outPtr
              refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _))
                (AtomSep.pure_sepConj_elim_left fun ⟨hout_ne, _, _, hout_bnd⟩ => ?_)
              dsimp only [regsOfGpr] at hout_ne hout_bnd ⊢
              prog_steps_block; prog_branch
              prog_enter; prog_steps_block
              rw [show ptsTo (slicePtr + 1#64) dqSlice rest =
                ptsTo (slicePtr + 1#64) dqSlice (List.drop 1 (8#8 :: rest)) from rfl]
              prog_ext_call! => _mc
              · dsimp only [regsOfGpr]
                refine ⟨by simp [hrest_len], by exact hout_bnd, ?_⟩
                simp [hrest_len] at hslice_bnd; bv_omega
              prog_steps_block
              unfold ResultNeg2Own; dsimp only [gprPost, regsOfGpr, matchGprList, Val.encodeLE, List.drop]
              sep_cancel
              refine Entails.trans ?_ (sepExists_intro _ (((initBs.drop 8).drop 8).drop 8))
              unfold RustBoxSliceOwn; dsimp only [ptsToU64]
              simp only [hrest_len, show ¬(1568 = 0) by decide, ↓reduceIte, BitVec.add_assoc]
              refine pure_sepConj_intro_left ⟨hsret48, by decide, by simp [hinitBs]⟩ ?_
              sep_cancel
              refine Entails.trans ?_ (sepExists_intro _ outPtr)
              refine pure_sepConj_intro_left ⟨by bv_omega, by decide, hout_ne, by exact hout_bnd⟩ ?_
              sep_cancel
            · have hrest_ne : rest.length ≠ 1568 := by simp at h1569; omega
              have hdec : kemPublicKeyDecode (8#8 :: rest) =
                  .error (.badKeyLength (8#8 :: rest).length) := by
                simp [kemPublicKeyDecode, hrest_ne]
              rw [hdec]
              rw [ptsTo_split_prefix_len hinitBs (k := 8) (by decide) (by decide),
                  ptsTo_split_prefix_len (by simp [hinitBs] : (initBs.drop 8).length = 40) (k := 8) (by decide) (by decide)]
              simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
              obtain ⟨w0, hw0⟩ := ptsTo_eq_ptsToU64_of_len8 (addr := sretPtr) (bs := initBs.take 8) (by simp [hinitBs])
              obtain ⟨w1, hw1⟩ := ptsTo_eq_ptsToU64_of_len8 (addr := sretPtr + 8#64) (bs := (initBs.drop 8).take 8) (by simp [hinitBs])
              rw [hw0, hw1]
              prog_steps_block; prog_branch
              prog_enter; prog_steps_block
              prog_ext_call! => hk
              refine AtomSep.pure_sepConj_elim_left fun hkret => ?_
              dsimp only [regsOfGpr] at hkret
              rw [hkret]
              have hne1569 : BitVec.ofNat 64 (8#8 :: rest).length ≠ 1569#64 := by
                intro h
                have ht := congrArg BitVec.toNat h
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64] at ht; exact h1569 ht
              prog_steps_block; prog_enter; prog_steps_block; prog_branch
              prog_enter; prog_steps_block
              have hjoin40 :
                  (ptsTo (sretPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (8#8 :: rest).length)) ∗
                    ptsTo (sretPtr + 16#64) .full ((initBs.drop 8).drop 8)) =
                    ptsTo (sretPtr + 8#64) .full
                      (leBytes64 (BitVec.ofNat 64 (8#8 :: rest).length) ++ (initBs.drop 8).drop 8) := by
                rw [ptsTo_append (by simp [leBytes64, hinitBs])]
                simp only [show (leBytes64 (BitVec.ofNat 64 (8#8 :: rest).length)).length = 8 from rfl,
                  BitVec.add_assoc]; rfl
              have htag33 : (0x8000000000000021#64 : BitVec 64) = speTagBaseWord + 33#64 := by decide
              have hspe := pack_spe_copy_err A.Block sretPtr 33
                (.badKeyLength (8#8 :: rest).length)
                (leBytes64 (BitVec.ofNat 64 (8#8 :: rest).length) ++ (initBs.drop 8).drop 8) hsret48
                (by decide) (spe_match_badKeyLen (8#8 :: rest).length _)
                (by simp [leBytes64, hinitBs])
              unfold ResultNeg2Own; dsimp only [gprPost, matchGprList, ptsToU64, Val.encodeLE] at hspe ⊢
              rw [← htag33] at hspe
              sep_rw [Entails.of_eq hjoin40]
              sep_rw [hspe]; sep_rw [hheap_drop]; sep_cancel
          · have hdec : kemPublicKeyDecode (b0 :: rest) = .error (.badKeyType b0) := by
              simp [kemPublicKeyDecode, hb0]
            rw [hdec]
            rw [ptsTo_split_prefix_len hinitBs (k := 8) (by decide) (by decide),
                ptsTo_split_prefix_len (by simp [hinitBs] : (initBs.drop 8).length = 40) (k := 1) (by decide) (by decide)]
            simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 1#64 = 9#64 from rfl]
            obtain ⟨w0, hw0⟩ := ptsTo_eq_ptsToU64_of_len8 (addr := sretPtr) (bs := initBs.take 8) (by simp [hinitBs])
            obtain ⟨b1, hb1⟩ := ptsTo_eq_ptsToU8_of_len1 (addr := sretPtr + 8#64) (bs := (initBs.drop 8).take 1) (by simp [hinitBs])
            rw [hw0, hb1]
            have hneb8 : BitVec.zeroExtend 32 b0 ≠ 8#32 := by
              intro h; exact hb0 (byte_eq_of_zext32_eq8 h)
            prog_steps_block; prog_branch
            prog_enter; prog_steps_block
            have hjoin40 :
                (ptsTo (sretPtr + 8#64) .full [b0] ∗ ptsTo (sretPtr + 9#64) .full ((initBs.drop 8).drop 1)) =
                  ptsTo (sretPtr + 8#64) .full (b0 :: (initBs.drop 8).drop 1) := by
              change _ = ptsTo (sretPtr + 8#64) .full ([b0] ++ (initBs.drop 8).drop 1)
              rw [ptsTo_append (by simp [hinitBs])]
              simp only [List.length_singleton, BitVec.add_assoc]; rfl
            dsimp only [Val.encodeLE]
            sep_rw [Entails.of_eq hjoin40]; sep_rw [hheap_drop]
            have htag31 : (0x800000000000001f#64 : BitVec 64) = speTagBaseWord + 31#64 := by decide
            have hspe := pack_spe_copy_err A.Block sretPtr 31 (.badKeyType b0) (b0 :: (initBs.drop 8).drop 1)
              hsret48 (by decide) (spe_match_badKeyType b0 _) (by simp [hinitBs])
            unfold ResultNeg2Own; dsimp only [gprPost, matchGprList, ptsToU64] at hspe ⊢
            rw [← htag31] at hspe; sep_rw [hspe]; sep_cancel)
    (hNodup := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)


theorem kem_public_key_deserialize_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cliKemPubDeserializeAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hklen : AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec) :
    AbiCallOk onExit (pl.atomAddr cliKemPubDeserializeAtom.id) ctx
      (kemPublicKeyDeserializeSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  kem_public_key_deserialize_code_gen_ok (mkMallocngCliAlloc m hpl_rt hrt hm)
    (by dsimp [mkMallocngCliAlloc, CliAllocIface.ofMallocng]; decide)
    sretPtr slicePtr dqSlice bs physAvail slotsAvail hpl_rt hno_ven hsym_mc hcode hmc_ctx hrt hklen
theorem kem_public_key_deserialize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hext : CliParseExtDeps onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr cliKemPubDeserializeAtom.id) ctx
      (kemPublicKeyDeserializeSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  kem_public_key_deserialize_code_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail
    hpl.runtime hpl.no_veneers hpl.sym_memcpy
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    hext.runtimeCtx hext.mallocCtx hext.kem_pub_key_len_ok

/-! ## 2. `<kem::Key<Public>>::serialize` (`cli` & `handshake`, `36i` each) -/

@[expose] def kemPublicKeySerializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.mallocStackNeed
  pre := fun rb =>
    let outLen := 1 + rawBs.length
    ⌜rb.x0 = rawPtr ∧ rb.x1 = BitVec.ofNat 64 rawBs.length ∧
      rawPtr.toNat + rawBs.length ≤ 2 ^ 64 ∧ outLen ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost outLen ≤ physAvail ∧ mallocSlotsCost outLen ≤ slotsAvail⌝ ∗
    ptsTo rawPtr dq rawBs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let outLen := 1 + rawBs.length
    ptsTo rawPtr dq rawBs ∗
    BoxSliceRegsOwn m.Block rb'.x0 rb'.x1 (0x08#8 :: rawBs) ∗
    m.Heap (physAvail - mallocPhysCost outLen) (slotsAvail - mallocSlotsCost outLen)

#derive_abi_frames kemPublicKeySerializeSpec

@[expose] def unifiedKemPublicKeySerializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx) (rawPtr : BitVec 64) (dq : Dfrac)
    (rawBs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + A.allocStackNeed
  pre := fun rb =>
    let outLen := 1 + rawBs.length
    ⌜rb.x0 = rawPtr ∧ rb.x1 = BitVec.ofNat 64 rawBs.length ∧
      rawPtr.toNat + rawBs.length ≤ 2 ^ 64 ∧ outLen ≤ A.maxReq ∧
      A.allocPhys outLen ≤ physAvail ∧ A.allocSlots outLen ≤ slotsAvail⌝ ∗
    ptsTo rawPtr dq rawBs ∗ A.Heap physAvail slotsAvail
  post := fun _ rb' =>
    let outLen := 1 + rawBs.length
    ptsTo rawPtr dq rawBs ∗
    BoxSliceRegsOwn A.Block rb'.x0 rb'.x1 (0x08#8 :: rawBs) ∗
    A.Heap (physAvail - A.allocPhys outLen) (slotsAvail - A.allocSlots outLen)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
theorem kem_public_key_serialize_code_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (A : CliAllocIface onExit pl ctx)
    (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hatom : atom = cliKemPubSerializeAtom ∨ atom = handshakeKemPubSerializeAtom)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (unifiedKemPublicKeySerializeSpec A rawPtr dq rawBs physAvail slotsAvail) := by
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl_rt hrt
  have halloc := A.alloc_ok physAvail slotsAvail
  have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq rawBs) :=
    AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq rawBs hsym_mc)
  let callees : List (Arm64ExtCallee onExit ctx cliKemPubSer_ccTable .sysv) := [
    Arm64ExtCallee.ofAbiCallOk 1 2 0 0 (pl.symAddr rustNoAllocShimSym)
      (gprPre VerifiedLibraries.RustStd.rustNoAllocShimSpec)
      (gprPost VerifiedLibraries.RustStd.rustNoAllocShimSpec)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim,
    Arm64ExtCallee.ofAbiCallOk 2 3 2 1 (pl.symAddr rustAllocSym)
      (gprPre (LibsignalBinary.Proofs.Common.AllocIfaceDefs.unifiedRdlAllocSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots physAvail slotsAvail A.allocStackNeed))
      (gprPost (LibsignalBinary.Proofs.Common.AllocIfaceDefs.unifiedRdlAllocSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots physAvail slotsAvail A.allocStackNeed))
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc,
    Arm64ExtCallee.ofAbiCallOk 3 4 3 1 (pl.symAddr "memcpy")
      (gprPre (memcpyUninitSpec dq rawBs)) (gprPost (memcpyUninitSpec dq rawBs))
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmc
  ]
  have hWp_shared : ∀ (entryAddr : BitVec 64) (extraSym : SymId → BitVec 64)
      (abPred : (AllocaId → BitVec 64) → Prop) (xs : List (BitVec 64)),
      xs.length = 2 →
      (ctx ∗ gprPre (unifiedKemPublicKeySerializeSpec A rawPtr dq rawBs physAvail slotsAvail) xs) ⊢
        wpProgCall arm64V4Arch .erased
          (Arm64ExtCallee.progOf 9 0 cliKemPubSer_l2 abPred)
          (Arm64ExtCallee.envCtxOf 9 entryAddr callees extraSym)
          { tlsBase := 0#64 } (fun o _ => onExit o) 9 0
          (xs.map (Val.int .w64))
          (fun rets => matchGprList 2 rets
            (gprPost (unifiedKemPublicKeySerializeSpec A rawPtr dq rawBs physAvail slotsAvail) xs)) := by
    intro entryAddr extraSym abPred xs hLen
    match xs with
    | [x0, x1] =>
      dsimp only [gprPre, gprPost, regsOfGpr, unifiedKemPublicKeySerializeSpec]
      refine entails_pull_pure fun ⟨hx0, hx1, hraw_bnd, hout_max, hphys, hslots⟩ => ?_
      subst x0 x1
      have hout63 : 1 + rawBs.length < 2 ^ 63 :=
        Nat.lt_of_le_of_lt (Nat.le_trans hout_max A.maxReq_le) max_malloc_req_lt_pow63
      have hraw64 : rawBs.length < 2 ^ 64 := by omega
      have hout64 : 1 + rawBs.length < 2 ^ 64 := by omega
      have hx1_add : BitVec.ofNat 64 rawBs.length + 1#64 = BitVec.ofNat 64 (1 + rawBs.length) := by
        bv_omega
      have hout_nat : (BitVec.ofNat 64 (1 + rawBs.length)).toNat = 1 + rawBs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hout64]
      have hovf_false : ¬((BitVec.ofNat 64 rawBs.length).toNat + 1 ≥ 2 ^ 64) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraw64]; omega
      have hbit63 : BitVec.ofNat 64 (1 + rawBs.length) &&& 0x8000000000000000#64 = 0#64 := by
        apply BitVec.eq_of_getElem_eq; intro i hi
        simp only [BitVec.getElem_and, BitVec.getElem_zero]
        by_cases h63 : i = 63
        · subst h63; rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]
          simp only [show (63 : Nat) < 64 by decide, decide_true, Bool.true_and]
          have hdiv : (1 + rawBs.length) / 2 ^ 63 = 0 := Nat.div_eq_of_lt hout63
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
        · obtain ⟨j, rfl⟩ : ∃ j : Fin 64, j.val = i := ⟨⟨i, hi⟩, rfl⟩
          have hj : (0x8000000000000000#64 : BitVec 64)[j.val]'j.isLt = false := by
            revert j h63; decide
          rw [hj]; simp
      prog_inline; intro ab _
      prog_steps_block; prog_branch
      · exfalso
        rename_i hovf
        simp only [evalOvfPred, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraw64,
          decide_eq_true_eq] at hovf
        dsimp only [W.bits] at hovf; omega
      · prog_enter; rw [hx1_add]; prog_steps_block
        rw [hbit63]; prog_branch
        prog_enter; prog_steps_block
        prog_ext_call! => _
        prog_steps_block
        prog_ext_call! => outPtr
        · dsimp only [regsOfGpr]; rw [hout_nat]
          exact ⟨by omega, hout_max, by decide, by change 1 ≤ _; omega, hphys, hslots⟩
        refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _))
          (AtomSep.pure_sepConj_elim_left fun ⟨hout_ne, _, _, hout_bnd⟩ => ?_)
        dsimp only [regsOfGpr] at hout_ne hout_bnd ⊢
        rw [hout_nat] at hout_bnd ⊢
        prog_steps_block; prog_branch
        prog_enter
        rw [ptsToUninit_add (addr := outPtr) (m := 1) (n := rawBs.length) (by omega)]
        prog_steps_block
        by_cases hz : rawBs.length = 0
        · have hnil : rawBs = [] := List.eq_nil_of_length_eq_zero hz; subst hnil
          simp only [List.length_nil, ptsToUninit_zero, Nat.add_zero] at hout_bnd ⊢
          prog_branch; prog_enter; prog_steps_block
          dsimp only [gprPost, regsOfGpr, matchGprList, BoxSliceRegsOwn, Val.encodeLE, Val.asInt]
          simp only [List.length_singleton, show ¬(1 = 0) by decide, ↓reduceIte]
          sep_cancel
        · have hne0 : BitVec.ofNat 64 rawBs.length ≠ 0#64 := ofNat64_ne_zero hz hraw64
          have hraw_nat : (BitVec.ofNat 64 rawBs.length).toNat = rawBs.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraw64]
          prog_branch
          prog_enter; prog_steps_block
          rw [show ptsToUninit (outPtr + 1#64) rawBs.length =
            ptsToUninit (outPtr + 1#64) (BitVec.ofNat 64 rawBs.length).toNat by rw [hraw_nat]]
          prog_ext_call! => _mc
          · dsimp only [regsOfGpr]; rw [hraw_nat]; refine ⟨rfl, by bv_omega, hraw_bnd⟩
          prog_steps_block; prog_enter; prog_steps_block
          dsimp only [gprPost, regsOfGpr, matchGprList, BoxSliceRegsOwn, Val.encodeLE, Val.asInt]
          have hjoin :
              (ptsTo outPtr .full [8#8] ∗ ptsTo (outPtr + 1#64) .full rawBs) =
                ptsTo outPtr .full (8#8 :: rawBs) := by
            change _ = ptsTo outPtr .full ([8#8] ++ rawBs)
            rw [ptsTo_append (by simp; omega)]; rfl
          sep_rw [Entails.of_eq hjoin]
          have hlen_eq : (8#8 :: rawBs).length = 1 + rawBs.length := by simp [Nat.add_comm]
          sep_cancel
          · rw [hlen_eq]; exact ⟨hout63, hout_ne, hout_bnd, rfl⟩
          · rw [hlen_eq]
            split
            · omega
            · exact Entails.rfl
  rcases hatom with rfl | rfl
  · let extraSym : SymId → BitVec 64 := fun
      | 0 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
      | 4 => pl.resolveTarget (.atom { unit := "libsignal_cli", idx := 135 } 0) 0
      | 5 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
      | _ => 0#64
    refine abiCallOk_of_midFn_ext_extra 9 0 2 2 cliKemPubSer_l2 callees extraSym
      (48 + A.allocStackNeed)
      (gprPre (unifiedKemPublicKeySerializeSpec A rawPtr dq rawBs physAvail slotsAvail))
      (gprPost (unifiedKemPublicKeySerializeSpec A rawPtr dq rawBs physAvail slotsAvail))
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (fun envCtx hSym hInd hConv hEnvCalls =>
        cliKemPubSer_lowerSoundWith onExit pl ctx envCtx A.allocStackNeed
          (fun d => Arm64ExtCallee.stackOf 9 (48 + A.allocStackNeed) callees d.sym)
          hcode (ctx_entails_atomVeneers hno_ven)
          (by
            intro d hd
            simp only [cliKemPubSer_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl <;>
              simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
                memcpyUninitSpec, VerifiedLibraries.RustStd.rustNoAllocShimSpec,
                LibsignalBinary.Proofs.Common.AllocIfaceDefs.unifiedRdlAllocSpec])
          (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
            intro d hd
            simp only [cliKemPubSer_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl <;>
              simp [Arm64ExtCallee.symAddrOf, callees, extraSym, Arm64ExtCallee.ofAbiCallOk,
                LinkPlacement.isUndefWeakTarget, rustNoAllocShimSym, rustAllocSym]))
          (by
            intro d hd
            simp only [cliKemPubSer_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl
            simp only [hSym, Arm64ExtCallee.symAddrOf, callees, extraSym, Arm64ExtCallee.ofAbiCallOk]
            rfl))
      (hWp_shared _ extraSym _)
      (hNodup := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
      (hSelfNotIn := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
  · let extraSym : SymId → BitVec 64 := fun
      | 0 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
      | 4 => pl.resolveTarget (.atom { unit := "libsignal_cli_handshake", idx := 115 } 0) 0
      | 5 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
      | _ => 0#64
    refine abiCallOk_of_midFn_ext_extra 9 0 2 2 cliKemPubSer_l2 callees extraSym
      (48 + A.allocStackNeed)
      (gprPre (unifiedKemPublicKeySerializeSpec A rawPtr dq rawBs physAvail slotsAvail))
      (gprPost (unifiedKemPublicKeySerializeSpec A rawPtr dq rawBs physAvail slotsAvail))
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (fun envCtx hSym hInd hConv hEnvCalls =>
        cliHandshakeKemPubSer_lowerSoundWith onExit pl ctx envCtx A.allocStackNeed
          (fun d => Arm64ExtCallee.stackOf 9 (48 + A.allocStackNeed) callees d.sym)
          hcode (ctx_entails_atomVeneers hno_ven)
          (by
            intro d hd
            simp only [cliHandshakeKemPubSer_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl <;>
              simp [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
                memcpyUninitSpec, VerifiedLibraries.RustStd.rustNoAllocShimSpec,
                LibsignalBinary.Proofs.Common.AllocIfaceDefs.unifiedRdlAllocSpec])
          (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
            intro d hd
            simp only [cliHandshakeKemPubSer_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl <;>
              simp [Arm64ExtCallee.symAddrOf, callees, extraSym, Arm64ExtCallee.ofAbiCallOk,
                LinkPlacement.isUndefWeakTarget, rustNoAllocShimSym, rustAllocSym]))
          (by
            intro d hd
            simp only [cliHandshakeKemPubSer_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl
            simp only [hSym, Arm64ExtCallee.symAddrOf, callees, extraSym, Arm64ExtCallee.ofAbiCallOk]
            rfl))
      (hWp_shared _ extraSym _)
      (hNodup := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
      (hSelfNotIn := by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)


theorem kem_public_key_serialize_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : MallocngIface onExit pl)
    (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hatom : atom = cliKemPubSerializeAtom ∨ atom = handshakeKemPubSerializeAtom)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (kemPublicKeySerializeSpec m rawPtr dq rawBs physAvail slotsAvail) :=
  kem_public_key_serialize_code_gen_ok atom (mkMallocngCliAlloc m hpl_rt hrt hm)
    rawPtr dq rawBs physAvail slotsAvail hatom hpl_rt hno_ven hsym_mc hcode hmc_ctx hrt
theorem kem_public_key_serialize_cli_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliKemPubSerializeAtom.id) ctx
      (kemPublicKeySerializeSpec m rawPtr dq rawBs physAvail slotsAvail) :=
  kem_public_key_serialize_code_ok cliKemPubSerializeAtom m rawPtr dq rawBs physAvail slotsAvail
    (.inl rfl) hpl.runtime hpl.no_veneers hpl.sym_memcpy
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) hrt hm

theorem kem_public_key_serialize_handshake_code_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeKemPubSerializeAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeKemPubSerializeAtom.id) ctx
      (kemPublicKeySerializeSpec m rawPtr dq rawBs physAvail slotsAvail) :=
  kem_public_key_serialize_code_ok handshakeKemPubSerializeAtom m rawPtr dq rawBs
    physAvail slotsAvail (.inr rfl) hpl_rt hno_ven hsym_mc hcode hmc_ctx hrt hm

theorem kem_public_key_serialize_handshake_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeKemPubSerializeAtom.id) ctx
      (kemPublicKeySerializeSpec m rawPtr dq rawBs physAvail slotsAvail) :=
  kem_public_key_serialize_code_ok handshakeKemPubSerializeAtom m rawPtr dq rawBs physAvail slotsAvail
    (.inr rfl) hpl.runtime hpl.no_veneers hpl.sym_memcpy
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) hrt hm

/-! ## 3. Re-exported `stores::decimal` Contracts (`Cli.ParseFmt2`) -/

theorem stores_decimal_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (id : BitVec 32)
    (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded decimalAtom pl)
    (hdr : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx
      (decimalSpec m sretPtr id physAvail slotsAvail) :=
  ParseFmt2.stores_decimal_code_ok m sretPtr id physAvail slotsAvail
    hpl_rt hno_ven hcode hdr hfg hrt hm

theorem stores_decimal_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (id : BitVec 32)
    (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx
      (decimalSpec m sretPtr id physAvail slotsAvail) :=
  ParseFmt2.stores_decimal_atom_ok m sretPtr id physAvail slotsAvail hpl hctx hrt hm

theorem stores_decimal_stores_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (id : BitVec 32)
    (physAvail slotsAvail : Nat)
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr decimalAtom.id) ctx
      (decimalSpec m sretPtr id physAvail slotsAvail) :=
  ParseFmt2.stores_decimal_stores_atom_ok m sretPtr id physAvail slotsAvail hpl hctx hrt hm

end LibsignalBinary.Proofs.Cli.ParseFmt1
