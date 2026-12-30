/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Defs
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# Mutated `HandshakeKeys::derive` Contract for `Natural/Bug01` (`SynPqxdh.NaturalBug01Derive`)

Proves the layout-generic `0-sorry` `AbiCallOk` contract `natBug01_handshake_keys_derive_sym_ok`
for the `62`-instruction patched `HandshakeKeys::derive` atom (`BugInjectionMutantAtoms`) compiled
under `natural-01-pqxdh-pqr-chain-key-alias`. Matches `Pqxdh2.handshakeKeysDeriveSpec` with
`deriveKeys := natBug01DeriveKeys F` (expanding 64 bytes and aliasing `pqrKey := ck`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Derive

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs StackBelow SepProp SepPersistent
  Entails Reaches Reaches_ptsTo_va_bound regsOwn ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append sepExists_intro pure_sepConj_elim_left sepImp_intro sepImp_mp
  sepConj_comm emp_sepConj sepConj_mono sepConj_mono_right pers_dup
)
open AtomSep.ObjLink (
  CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open CryptoGames.HKDF (hkdf hkdfExtract hkdfExpand)
open CryptoGames.LibsignalSession (ShaCompress)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCryptoCtx sha256CompressSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ChainKeyAt)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (bytes32_chunks2)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  hmacSha256Bytes hmacSha256Bytes_length HmacSha256At HmacSha256Own
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfExtractRawBytes hkdfExtractRawBytes_length
  HkdfSaltRegs HkdfSaltMem hkdfExtractSpec
  hkdfExtractSpec_frameX16 hkdfExtractSpec_frameX30 hkdf_extract_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand (hkdf_expand_multi_info_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_pure_4th reaches_forget_ptsTo reaches_merge_uninit
  ptsToU64_pair_eq simdCsEq_refl simdCsEq_v8_15 memcpy_in_rt
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  handshakeKeysDeriveSym HandshakeKeysAt pqxdhInfoBytes pqxdhInfoBytes_eq_rodata
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  handshakeKeysDeriveSpec simdCsEq_trans_csp reaches_split_uninit
  leBytes128_pair_of_len32 qpair_copy_eq split_hmac144_9 reaches_forget_hmacAt
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Defs (
  natBug01DeriveKeys hkdfExpand_64_length
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  hkdfExtractSpec_frameX16 hkdfExtractSpec_frameX30

abbrev natBug01DeriveAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB4_13HandshakeKeys6deriveAtom

private theorem intro_ro_pqxdhInfo_atom {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hro : ctx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl) :
    ctx ⊢ ctx ∗
      (⌜(pl.atomAddr
          LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat
          + 46 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr
          LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
          .discarded pqxdhInfoBytes) := by
  let a := LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
  have hpure : RODataAtomLoaded a pl ⊢ ⌜(pl.atomAddr a.id).toNat + 46 ≤ 2 ^ 64⌝ :=
    Entails.trans (roDataAtomLoaded_bounds a pl)
      (by rw [← AtomSep.sepConj_emp ⌜_⌝]
          exact pure_sepConj_elim_left fun ⟨_, hb⟩ => by
            rw [pure_eq_emp (by have : a.size = 46 := rfl; omega)]; exact Entails.rfl)
  have hbnd : RODataAtomLoaded a pl ⊢
      ⌜(pl.atomAddr a.id).toNat + 46 ≤ 2 ^ 64⌝ ∗ RODataAtomLoaded a pl :=
    AtomSep.assert_pure_left hpure
  have hpts : RODataAtomLoaded a pl ⊢ ptsTo (pl.atomAddr a.id) .discarded pqxdhInfoBytes := by
    rw [pqxdhInfoBytes_eq_rodata]
    exact roDataAtomLoaded_noRelocs (atom := a) (pl := pl) rfl rfl
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro (Entails.trans hbnd (sepConj_mono_right _ hpts))))

private theorem split_bytes64 (bs : List (BitVec 8)) (h : bs.length = 64) :
    bs = bs.take 32 ++ (bs.drop 32).take 32 := by
  have h32 : (bs.drop 32).take 32 = bs.drop 32 := List.take_of_length_le (by simp [h])
  rw [h32, List.take_append_drop]

set_option maxHeartbeats 400000 in
/-- Layout-generic `AbiCallOk` contract for `Natural/Bug01`'s mutated 62-instruction
`HandshakeKeys::derive` atom (`pqrKey := ck`). -/
theorem natBug01_handshake_keys_derive_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (sretPtr secretsPtr : BitVec 64) (dqSec : Dfrac) (secretsBs : List (BitVec 8))
    (pa sa stackNeed : Nat)
    (hstack : 432 + 5120 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded natBug01DeriveAtom pl)
    (hro362 : ctx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (haddr_ext : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId =
      pl.atomAddr
      LibsignalBinary.Generated.Protocol.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId)
    (haddr_exp : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId =
      pl.atomAddr
      LibsignalBinary.Generated.Protocol.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId)
    (haddr_ro362 : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId =
      pl.atomAddr
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId)
    (hv34 : pl.veneerAt natBug01DeriveAtom.id 0x34 = none)
    (hv90 : pl.veneerAt natBug01DeriveAtom.id 0x90 = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr natBug01DeriveAtom.id) ctx
      (handshakeKeysDeriveSpec (natBug01DeriveKeys F) heap sretPtr secretsPtr dqSec secretsBs
        pa sa stackNeed) := by
  let minStack := 432 + 5120
  refine AbiCallOk.conseq
    (spec := handshakeKeysDeriveSpec (natBug01DeriveKeys F) heap sretPtr secretsPtr dqSec secretsBs
      pa sa minStack)
    hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  -- `sym_steps` / `sym_call` resolve `CodeAtomLoaded` and `veneerAt` hints from the local context
  -- after opening `hro362` (`ctx ∗ ptsTo ...`) and duplicating `ctx` (`ctx ∗ ptsTo ... ∗ ctx`).
  have hcode' :
      ctx ∗ ptsTo (pl.atomAddr
        LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
        .discarded pqxdhInfoBytes ⊢
      CodeAtomLoaded natBug01DeriveAtom pl :=
    Entails.trans (sepConj_mono hcode Entails.rfl) (by sep_cancel)
  have hcode2 :
      ctx ∗ ptsTo (pl.atomAddr
        LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
        .discarded pqxdhInfoBytes ∗ ctx ⊢
      CodeAtomLoaded natBug01DeriveAtom pl :=
    Entails.trans (sepConj_mono hcode Entails.rfl) (by sep_cancel)
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [handshakeKeysDeriveSpec]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, _hsec61, hsretAl, hsret100, hsecBnd⟩ => ?_
  subst hx8 hx0
  have hsec_with_59 :
      ∀ {P post},
        (P ⊢ ptsTo rb0.x0 dqSec secretsBs ∗ (ptsTo rb0.x0 dqSec secretsBs -∗ P)) →
        (secretsBs.length < 2 ^ 59 → Reaches onExit (pl.atomAddr natBug01DeriveAtom.id) P post) →
        Reaches onExit (pl.atomAddr natBug01DeriveAtom.id) P post := by
    intro P post hsp_p hk
    by_cases hnil : secretsBs = []
    · exact hk (by simp [hnil])
    · refine Reaches.mono_pre hsp_p (Reaches_ptsTo_va_bound hnil fun hva => ?_)
      have h59 : secretsBs.length < 2 ^ 59 := by
        have : USER_VA_LIMIT = 2 ^ 48 := rfl
        omega
      exact Reaches.mono_pre
        (Entails.trans (Entails.of_eq (sepConj_comm _ _))
          (sepImp_mp (ptsTo rb0.x0 dqSec secretsBs) P))
        (hk h59)
  refine hsec_with_59 (by sep_frame; exact sepImp_intro (by sep_frame)) fun hsec59 => ?_
  sym_stack_alloc 432
  let sp := rb0.sp - 432#64
  have hsp432 : 432 ≤ rb0.sp.toNat := by omega
  have hsp_lt := rb0.sp.isLt
  sym_steps
  rw [show rb0.sp - 432#64 + 32#64 + 32#64 = (rb0.sp - 432#64) + 0x40#64 by bv_omega]
  refine reaches_split_uninit ((rb0.sp - 432#64) + 0x40#64) 144 176 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show ((rb0.sp - 432#64) + 0x40#64) + BitVec.ofNat 64 144 =
        (rb0.sp - 432#64) + 0xd0#64 by bv_omega,
      show ((rb0.sp - 432#64) + 0x180#64) - 0xb0#64 = (rb0.sp - 432#64) + 0xd0#64 by bv_omega,
      hx1]
  have hext := hkdf_extract_atom_ok F (heap pa sa) ((rb0.sp - 432#64) + 0xd0#64) 0#64 rb0.x0 .full
    dqSec none secretsBs hcrypto hpl.no_veneers hsha256 hmemcpy hmemset
  have haddr_ext' :
      pl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId =
      pl.atomAddr LibsignalBinary.Proofs.Protocol.CryptoHkdf1.hkdfExtractAtom.id := haddr_ext
  rw [← haddr_ext'] at hext
  have hsaltRegs : HkdfSaltRegs 0#64 rb0.x2 0#64 none := rfl
  dsimp only [hkdfExtractSpec, HkdfSaltMem] at hext
  sym_call hext
  have hs1 := simdCsEq_trans_csp (simdCsEq_refl rb0) ‹_›
  set prk := hkdfExtractRawBytes F none secretsBs
  have hprk32 : prk.length = 32 := hkdfExtractRawBytes_length F none secretsBs
  dsimp only [HmacSha256Own, HmacSha256At]
  sym_open_inv as ⟨bufPad, _, hb144, hpad63⟩
  have hhmac144 : (hmacSha256Bytes F prk [] bufPad).length = 144 :=
    hmacSha256Bytes_length F prk [] bufPad hpad63
  generalize hbs144 : hmacSha256Bytes F prk [] bufPad = bs144 at hhmac144 ⊢
  generalize hprk_gen : prk = prk0 at hprk32 hbs144 ⊢
  rw [show (rb0.sp - 432#64) + 0xd0#64 = sp + 0xd0#64 from rfl,
      show rb0.sp - 432#64 + 240#64 = sp + 0xf0#64 from rfl,
      split_hmac144_9 (sp + 0xf0#64) bs144 hhmac144 hb144,
      bytes32_chunks2 prk0 hprk32, ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]),
      show (leBytes128 (word128OfBytesLE prk0 0)).length = 16 by simp [AtomSep.Pure.leBytes128_length]]
  refine Reaches.mono_pre (by sep_rw [intro_ro_pqxdhInfo_atom hro362]; exact Entails.rfl) ?_
  sym_open_inv as ⟨hinfoBnd⟩
  dsimp only [sp]
  sym_steps
  simp only [qpair_copy_eq]
  refine reaches_forget_ptsTo sp 32 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_forget_ptsTo (sp + 0x20#64) 32 (by sep_frame; exact Entails.rfl)
    (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_merge_uninit sp 32 32 (by decide)
    (by rw [show sp + BitVec.ofNat 64 32 = sp + 0x20#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  have hpack_hmac_dst :
      (ptsTo ((rb0.sp - 432#64) + 0x40#64) .full (leBytes128 (word128OfBytesLE bs144 0)) ∗
        ptsTo ((rb0.sp - 432#64) + 0x50#64) .full
          (leBytes128 (word128OfBytesLE bs144 16) ++ leBytes128 (word128OfBytesLE bs144 32)) ∗
        ptsTo (((rb0.sp - 432#64) + 0x40#64) + 48#64) .full
          (leBytes128 (word128OfBytesLE bs144 48) ++ leBytes128 (word128OfBytesLE bs144 64)) ∗
        ptsTo ((rb0.sp - 432#64) + 0x90#64) .full (leBytes128 (word128OfBytesLE bs144 80)) ∗
        ptsTo ((rb0.sp - 432#64) + 0xa0#64) .full
          (leBytes128 (word128OfBytesLE bs144 96) ++ leBytes128 (word128OfBytesLE bs144 112)) ∗
        ptsTo (((rb0.sp - 432#64) + 0x40#64) + 128#64) .full
          (leBytes128 (word128OfBytesLE bs144 128))) ⊢
      HmacSha256At F ((rb0.sp - 432#64) + 0x40#64) .full prk0 [] := by
    rw [show (rb0.sp - 432#64) + 0x50#64 = ((rb0.sp - 432#64) + 0x40#64) + 16#64 by bv_omega,
        show (rb0.sp - 432#64) + 0x90#64 = ((rb0.sp - 432#64) + 0x40#64) + 80#64 by bv_omega,
        show (rb0.sp - 432#64) + 0xa0#64 = ((rb0.sp - 432#64) + 0x40#64) + 96#64 by bv_omega,
        ← split_hmac144_9 ((rb0.sp - 432#64) + 0x40#64) bs144 hhmac144 (by bv_omega),
        ← hbs144]
    refine Entails.trans ?_ (sepExists_intro _ bufPad)
    rw [pure_eq_emp ⟨by bv_omega, by bv_omega, hpad63⟩, emp_sepConj]
    exact Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hpack_hmac_dst]; exact Entails.rfl) ?_
  have hexp := hkdf_expand_multi_info_atom_ok F (heap pa sa) ((rb0.sp - 432#64) + 0x40#64)
    ((rb0.sp - 432#64) + 0xd0#64)
    (pl.atomAddr LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
    (rb0.sp - 432#64) .full .full .discarded prk0 pqxdhInfoBytes 64
    hcrypto hpl.no_veneers hsha256 hmemcpy hmemset
  have haddr_exp' :
      pl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId =
      pl.atomAddr LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.hkdfExpandMultiInfoAtom.id :=
    haddr_exp
  have haddr_ro362' :
      pl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId =
      pl.atomAddr LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id :=
    haddr_ro362
  rw [← haddr_exp'] at hexp
  dsimp only [sp]
  rw [← ptsToU64_pair_eq,
      show ((rb0.sp - 432#64) + 0xd0#64) + 8#64 = (rb0.sp - 432#64) + 216#64 by bv_omega,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 46#64) =
        BitVec.ofNat 64 pqxdhInfoBytes.length from rfl,
      show ((rb0.sp - 432#64) + 0x180#64) - 0xb0#64 = (rb0.sp - 432#64) + 0xd0#64 by bv_omega,
      haddr_ro362']
  sym_call hexp
  have hs2 := simdCsEq_trans_csp hs1 ‹_›
  have hpack_info_cell :
      (ptsToU64 ((rb0.sp - 432#64) + 0xd0#64) .full
          (pl.atomAddr
            LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) ∗
        ptsToU64 (((rb0.sp - 432#64) + 0xd0#64) + 8#64) .full
          (BitVec.ofNat 64 pqxdhInfoBytes.length)) ⊢
      ptsTo ((rb0.sp - 432#64) + 0xd0#64) .full
        (leBytes64 (pl.atomAddr
            LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id) ++
          leBytes64 (BitVec.ofNat 64 pqxdhInfoBytes.length)) := by
    rw [ptsToU64_pair_eq]
    exact Entails.rfl
  have hpack_hmac_src :
      (ptsTo ((rb0.sp - 432#64) + 0xf0#64) .full (leBytes128 (word128OfBytesLE bs144 0)) ∗
        ptsTo (((rb0.sp - 432#64) + 0xf0#64) + 16#64) .full
          (leBytes128 (word128OfBytesLE bs144 16) ++ leBytes128 (word128OfBytesLE bs144 32)) ∗
        ptsTo (((rb0.sp - 432#64) + 0xf0#64) + 48#64) .full
          (leBytes128 (word128OfBytesLE bs144 48) ++ leBytes128 (word128OfBytesLE bs144 64)) ∗
        ptsTo (((rb0.sp - 432#64) + 0xf0#64) + 80#64) .full
          (leBytes128 (word128OfBytesLE bs144 80)) ∗
        ptsTo (((rb0.sp - 432#64) + 0xf0#64) + 96#64) .full
          (leBytes128 (word128OfBytesLE bs144 96) ++ leBytes128 (word128OfBytesLE bs144 112)) ∗
        ptsTo (((rb0.sp - 432#64) + 0xf0#64) + 128#64) .full
          (leBytes128 (word128OfBytesLE bs144 128))) ⊢
      HmacSha256At F ((rb0.sp - 432#64) + 0xf0#64) .full prk0 [] := by
    rw [← split_hmac144_9 ((rb0.sp - 432#64) + 0xf0#64) bs144 hhmac144 hb144, ← hbs144]
    refine Entails.trans ?_ (sepExists_intro _ bufPad)
    rw [pure_eq_emp ⟨by bv_omega, hb144, hpad63⟩, emp_sepConj]
    exact Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hpack_info_cell, hpack_hmac_src]; exact Entails.rfl) ?_
  refine reaches_forget_hmacAt ((rb0.sp - 432#64) + 0x40#64) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 432#64) + 0xd0#64) 16
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (((rb0.sp - 432#64) + 0xd0#64) + 16#64) 16
    (by sep_frame; exact Entails.rfl) (by simp [AtomSep.Pure.leBytes128_length]) ?_
  refine reaches_forget_hmacAt ((rb0.sp - 432#64) + 0xf0#64) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 432#64) + 0x40#64) 144 16 (by decide)
    (by rw [show ((rb0.sp - 432#64) + 0x40#64) + BitVec.ofNat 64 144 =
          (rb0.sp - 432#64) + 0xd0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 432#64) + 0x40#64) 160 16 (by decide)
    (by rw [show ((rb0.sp - 432#64) + 0x40#64) + BitVec.ofNat 64 160 =
          ((rb0.sp - 432#64) + 0xd0#64) + 16#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ((rb0.sp - 432#64) + 0x40#64) 176 144 (by decide)
    (by rw [show ((rb0.sp - 432#64) + 0x40#64) + BitVec.ofNat 64 176 =
          (rb0.sp - 432#64) + 0xf0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  subst hprk_gen
  set okm := hkdfExpand F prk pqxdhInfoBytes 64
  have hokm64 : okm.length = 64 := hkdfExpand_64_length F prk pqxdhInfoBytes
  have hrk32 : (okm.take 32).length = 32 := by rw [List.length_take, hokm64]; omega
  have hck32 : ((okm.drop 32).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm64]; omega
  rw [split_bytes64 okm hokm64,
      ptsTo_append (bs1 := okm.take 32) (by rw [hrk32, hck32]; decide),
      hrk32,
      show (rb0.sp - 432#64) + BitVec.ofNat 64 32 = (rb0.sp - 432#64) + 0x20#64 by bv_omega,
      ← leBytes128_pair_of_len32 hrk32,
      ← leBytes128_pair_of_len32 hck32]
  sym_steps
  simp only [qpair_copy_eq]
  have hs3 := simdCsEq_v8_15 hs2
  sym_stack_free
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hs3
  sym_ret
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  have hprk_eq : prk = hkdfExtract F none secretsBs := rfl
  have hokm_eq : okm = hkdfExpand F prk pqxdhInfoBytes 64 := rfl
  dsimp only [natBug01DeriveKeys, hkdf, HandshakeKeysAt, ChainKeyAt]
  rw [← hprk_eq, ← hokm_eq,
      pure_eq_emp ⟨hsret100, hrk32, hck32⟩, emp_sepConj,
      pure_eq_emp (by bv_omega : (rb0.x8 + 0x40#64).toNat + 36 ≤ 2 ^ 64), emp_sepConj,
      keyToBytes32_bytesToKey32 hck32,
      leBytes128_pair_of_len32 hrk32,
      leBytes128_pair_of_len32 hck32]
  simp only [ptsToU32, BitVec.add_assoc, BitVec.reduceAdd, show BitVec.truncate 32 0#64 = 0#32 from rfl]
  sep_cancel

/-- Symbol-addressed `AbiCallOk` contract for `Natural/Bug01`'s mutated `HandshakeKeys::derive`. -/
theorem natBug01_handshake_keys_derive_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (sretPtr secretsPtr : BitVec 64) (dqSec : Dfrac) (secretsBs : List (BitVec 8))
    (pa sa stackNeed : Nat)
    (hstack : 432 + 5120 ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hsym : pl.symAddr handshakeKeysDeriveSym = pl.atomAddr natBug01DeriveAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded natBug01DeriveAtom pl)
    (hro362 : ctx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (haddr_ext : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId =
      pl.atomAddr
      LibsignalBinary.Generated.Protocol.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId)
    (haddr_exp : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId =
      pl.atomAddr
      LibsignalBinary.Generated.Protocol.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId)
    (haddr_ro362 : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId =
      pl.atomAddr
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId)
    (hv34 : pl.veneerAt natBug01DeriveAtom.id 0x34 = none)
    (hv90 : pl.veneerAt natBug01DeriveAtom.id 0x90 = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 (heap pa sa) stPtr blkPtr dqBlk st n bs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr handshakeKeysDeriveSym) ctx
      (handshakeKeysDeriveSpec (natBug01DeriveKeys F) heap sretPtr secretsPtr dqSec secretsBs
        pa sa stackNeed) := by
  rw [hsym]
  exact natBug01_handshake_keys_derive_atom_ok F heap sretPtr secretsPtr dqSec secretsBs pa sa
    stackNeed hstack hpl hcode hro362 hcrypto hrt haddr_ext haddr_exp haddr_ro362 hv34 hv90
    hsha256 hmemset

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Derive
