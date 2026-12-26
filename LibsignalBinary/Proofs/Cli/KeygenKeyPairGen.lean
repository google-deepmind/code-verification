/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.KeygenCryptoDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5KeygenKpGenDecomp
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.Top
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PlacementExtra
import LibsignalBinary.Proofs.Cli.Coins

/-!
# Verification of `libsignal_core::curve::KeyPair::generate::<Coins>` (`KeygenKeyPairGen`)

Clean-room ProofLib V5 proof establishing `AbiCallOk` for `keyPairGenerateCoinsAtom` (`32`
instructions: `Coins::fill_bytes` 32 B, X25519 scalar clamping, `PrivateKey::derive_public_key_bytes`,
and `StaticSecret::drop`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenKeyPairGen

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails MachineRegs SepProp SepPersistent
  ptsTo ptsToU8 ptsToUninit
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono
)
open AtomSep.ABI.V2 (
  AtomVeneersLoaded CallSig CallSpec FnSpecAt
  atomVeneersLoaded_of_relocs fnSpecAt_of_abiCallOk
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.Ratchet (clampScalar)
open GeneratedLean.VDec.CliV5KeygenKpGenDecomp (
  cliKeygenKpGen_cc cliKeygenKpGen_ccTable cliKeygenKpGen_hints cliKeygenKpGen_l2
  cliKeygenKpGen_lowerSoundWith
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder (
  x25519Pubkey_eq_edBasepoint
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (
  x25519PublicKeyFromSecretSpec x25519PublicKeyFromSecretSpec_frameX16
  x25519Drop32CallSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (
  Curve25519LoadedCtx curve25519_holds
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  KeyPairAt PublicKeyAt PrivateKeyAt
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (
  ProtocolExtraCtx derivePublicKeyBytesSym derive_public_key_bytes_sym_ok
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsCodeCtx CoinsState coinsDraw coinsDraw_fst_length
  ratchetCoinsFillBytesSym ratchetCoinsFillBytesUninitSpec
  ratchet_coins_fill_bytes_uninit_sym_ok
)
open LibsignalBinary.Proofs.Cli.KeygenCryptoDefs (
  keyPairGenerateCoinsSym keyPairGenerateCoinsAtom keyPairGenCallOffs
  KeygenCryptoPlacement KeygenCryptoLoadedCtx KeygenCryptoPrimaryCtx
  keyPairGenerateCoinsSpec keyPairFromTape
)
open ProofLib.V4 (SymId Val)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx FrameChunksAbLayout aapcs64CallConv aapcs64Sret
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr arm64ExtSound_withCall_sret
  arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr
  wpProgOps_call_ext_gpr1 wpProgOps_call_ext_gpr1_bupd wpProgOps_call_ext_sret
)

private def staticDropSym : String :=
  "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop"

private theorem abiCallOk_of_forall_reg {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {α : Type} (sel : MachineRegs → α)
    (specOf : α → AbiSpec)
    (hstk : ∀ a, (specOf a).stackNeed ≤ spec.stackNeed)
    (hpre : ∀ rb, spec.pre rb ⊢ (specOf (sel rb)).pre rb)
    (hpost : ∀ rb rb', (specOf (sel rb)).post rb rb' ⊢ spec.post rb rb')
    (hok : ∀ a, AbiCallOk onExit entry ctx (specOf a)) :
    AbiCallOk onExit entry ctx spec := by
  rw [AtomSep.AbiCallOk.def_iff]
  intro rb cap hsp hcap
  exact AtomSep.Reaches.conseq
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hpre rb))))
    (fun _ => sepConj_mono Entails.rfl
      (AtomSep.sepExists_mono fun rb' =>
        sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hpost rb rb')))))
    ((AtomSep.AbiCallOk.def_iff.mp (hok (sel rb))) rb cap hsp (Nat.le_trans (hstk (sel rb)) hcap))

private def kpGenSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr ratchetCoinsFillBytesSym
  | 1 => pl.symAddr derivePublicKeyBytesSym
  | 2 => pl.symAddr staticDropSym
  | 3 => pl.atomAddr keyPairGenerateCoinsAtom.id
  | _ => 0#64

private def kpGenStackOf : SymId → Nat
  | 0 => 80
  | 1 => 1920
  | 2 => 512
  | 3 => 2016
  | _ => 0

private def fillPreFn (pl : LinkPlacement) (dqTape : Dfrac) (nextPtr : BitVec 64)
    (tape : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [_, dstPtr, len] =>
      ⌜len.toNat = 32 ∧ dstPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit dstPtr 32 ∗ CoinsState pl dqTape nextPtr tape
  | _ => ⌜False⌝

private def fillPostFn (pl : LinkPlacement) (dqTape : Dfrac) (nextPtr : BitVec 64)
    (tape : List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [_, dstPtr, _], [_] =>
      let nowLen := min tape.length 32
      ptsTo dstPtr .full (coinsDraw tape 32).1 ∗
      ptsTo nextPtr dqTape (tape.take nowLen) ∗
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)
  | _, _ => ⌜False⌝

private def deriveCallSpec (cl : List (BitVec 8)) : CallSpec where
  sig := CallSig.sret 1 1920 .sysv
  pre := fun xs => match xs with
    | [.gpr sretPtr, .gpr skPtr] =>
        ⌜cl.length = 32 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ skPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsToUninit sretPtr 32 ∗ ptsTo skPtr .full cl
    | _ => ⌜False⌝
  post := fun xs _ => match xs with
    | [.gpr sretPtr, .gpr skPtr] =>
        ptsTo sretPtr .full
          (VerifiedLibraries.Common.natToLeBytes 32
            (LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs.edToMontU
              (VerifiedLibraries.Common.edSmul
                (VerifiedLibraries.Common.clampScalar cl)
                VerifiedLibraries.Common.edBasepoint))) ∗
        ptsTo skPtr .full cl
    | _ => ⌜False⌝

private def dropPreFn (cl : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [ptr] => ⌜cl.length = 32 ∧ ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ptr .full cl
  | _ => ⌜False⌝

private def dropPostFn : List (BitVec 64) → List (BitVec 64) → SepProp
  | [ptr], [_] => ptsToUninit ptr 32
  | _, _ => ⌜False⌝

private def kpGenExt (pl : LinkPlacement) (dqTape : Dfrac) (nextPtr : BitVec 64)
    (tape cl : List (BitVec 8)) : Arm64EnvCtx :=
  (((Arm64EnvCtx.empty (kpGenSymAddr pl) cliKeygenKpGen_ccTable).withCall
      0 1 (mkV4GprSpec 1 3 1 (fillPreFn pl dqTape nextPtr tape) (fillPostFn pl dqTape nextPtr tape))).withCall
      1 2 (ProofLib.Arm64.V5.V4CallSpec.ofCallSpecSret 2 1 (deriveCallSpec cl))).withCall
      2 3 (mkV4GprSpec 3 1 1 (dropPreFn cl) dropPostFn)

private def kpGenProg : MidProg :=
  MidProg.add MidProg.empty 3
    { fn := cliKeygenKpGen_l2
      cc := 0
      abPred := FrameChunksAbLayout cliKeygenKpGen_hints.frameSize cliKeygenKpGen_hints.chunks }

private def kpGenPreFn (pl : LinkPlacement) (dqTape : Dfrac) (outPtr coinsPtr nextPtr : BitVec 64)
    (tape : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [x0, x1] =>
      ⌜x0 = outPtr ∧ x1 = coinsPtr ∧ outPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 64 ∗ CoinsState pl dqTape nextPtr tape
  | _ => ⌜False⌝

private def kpGenPostFn (pl : LinkPlacement) (dqTape : Dfrac) (outPtr nextPtr : BitVec 64)
    (tape : List (BitVec 8)) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, _ =>
      let nowLen := min tape.length 32
      KeyPairAt outPtr .full (keyPairFromTape tape) ∗
      ptsTo nextPtr dqTape (tape.take nowLen) ∗
      CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 nowLen) (tape.drop nowLen)

private theorem ptsTo_32_split_16 (ptr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hlen : bs.length = 32) :
    ptsTo ptr dq bs =
      (ptsTo ptr dq (Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0)) ∗
       ptsTo (ptr + 16#64) dq (Arm64.leBytes128 (Arm64.word128OfBytesLE bs 16))) := by
  have hdrop_len : (bs.drop 16).length ≤ 16 := by simp [hlen]
  have hbs : bs = (bs.drop 0).take 16 ++ (bs.drop 16).take 16 := by
    simp only [List.drop_zero]
    rw [List.take_of_length_le hdrop_len, List.take_append_drop]
  have h0 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)
  have h16 := AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)
  have hlen0 : ((bs.drop 0).take 16).length = 16 := by simp [hlen]
  have happ := ptsTo_append (addr := ptr) (dq := dq)
    (bs1 := (bs.drop 0).take 16) (bs2 := (bs.drop 16).take 16) (by simp [hlen])
  rw [← hbs, hlen0, ← h0, ← h16] at happ
  exact happ

private theorem ptsTo_32_merge_16_prefix (ptr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hlen : bs.length = 32) (R : SepProp) :
    (ptsTo (ptr + 16#64) dq (Arm64.leBytes128 (Arm64.word128OfBytesLE bs 16)) ∗
     ptsTo ptr dq (Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0)) ∗ R) =
    (ptsTo ptr dq bs ∗ R) := by
  rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm (ptsTo (ptr + 16#64) _ _),
      ← ptsTo_32_split_16 ptr dq hlen]

private theorem clamp_split32 {raw : List (BitVec 8)} (h32 : raw.length = 32) :
    ∃ b0 mid30 b31, mid30.length = 30 ∧
      raw = [b0] ++ mid30 ++ [b31] ∧
      (clampScalar ⟨raw, h32⟩).toList =
        [b0 &&& 0xf8#8] ++ mid30 ++ [(b31 &&& 0x7f#8) ||| 0x40#8] := by
  rcases raw with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at h32; done)
  exact ⟨b0, [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30], b31, rfl, rfl, rfl⟩

private theorem ptsTo_split_1_30_1 (p : BitVec 64) (b0 : BitVec 8) (mid30 : List (BitVec 8))
    (b31 : BitVec 8) (h30 : mid30.length = 30) :
    ptsTo p .full ([b0] ++ mid30 ++ [b31]) =
      (ptsToU8 p .full b0 ∗ ptsTo (p + 1#64) .full mid30 ∗ ptsToU8 (p + 31#64) .full b31) := by
  have s1 := ptsTo_append (addr := p) (dq := .full) (bs1 := [b0]) (bs2 := mid30 ++ [b31]) (by simp [h30])
  have s2 := ptsTo_append (addr := p + 1#64) (dq := .full) (bs1 := mid30) (bs2 := [b31]) (by simp [h30])
  rw [show ([b0] : List (BitVec 8)).length = 1 from rfl] at s1
  rw [h30, show (p + 1#64) + 30#64 = p + 31#64 by bv_omega] at s2
  rw [List.append_assoc, s1, s2]
  rfl

private theorem clamp_bfxil_v5 (b : BitVec 8) :
    BitVec.truncate 8 (ProofLib.V4.bvInsertBits 0 6 (64#32) (BitVec.zeroExtend 32 b)) =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  unfold ProofLib.V4.bvInsertBits
  ext i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth,
    BitVec.getElem_or, BitVec.getElem_and]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem clamp_and_f8_v5 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 32 b &&& 248#32) = b &&& 0xf8#8 := by
  ext i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_and]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

private theorem kpGenExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : KeygenCryptoPlacement pl) (dqTape : Dfrac) (nextPtr : BitVec 64)
    (tape cl : List (BitVec 8)) (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) :
    Arm64ExtSound onExit ctx (kpGenExt pl dqTape nextPtr tape cl) kpGenStackOf .sysv := by
  have hctx_coins : ctx ⊢ CoinsCodeCtx pl :=
    Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)
  have hctx_c25519 : ctx ⊢ Curve25519LoadedCtx pl :=
    Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)
  have hctx_extra : ctx ⊢ ProtocolExtraCtx pl :=
    Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)
  have hc25519 := curve25519_holds hpl.curve25519
  have hmont := hc25519.montgomery (onExit := onExit) hctx_c25519
  have hfill_abi : AbiCallOk onExit (pl.symAddr ratchetCoinsFillBytesSym) ctx
      { stackNeed := 80
        pre := fun rb => fillPreFn pl dqTape nextPtr tape (aapcs64GprVals 3 rb)
        post := fun rb rb' => fillPostFn pl dqTape nextPtr tape (aapcs64GprVals 3 rb) (aapcs64GprVals 1 rb') } := by
    refine abiCallOk_of_forall_reg (fun rb => rb.x1)
      (fun dstPtr => ratchetCoinsFillBytesUninitSpec pl dqTape dstPtr nextPtr 32 tape)
      (fun _ => Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
      (fun dstPtr => ratchet_coins_fill_bytes_uninit_sym_ok (onExit := onExit) dqTape dstPtr nextPtr 32 tape hpl.coins hctx_coins)
    exact pure_sepConj_elim_left fun ⟨h32, hbnd⟩ => pure_sepConj_intro_left ⟨rfl, h32, hbnd⟩ Entails.rfl
  have hderive_fn : ctx ⊢ FnSpecAt onExit (pl.symAddr derivePublicKeyBytesSym) (deriveCallSpec cl) := by
    refine fnSpecAt_of_abiCallOk <|
      abiCallOk_of_forall_reg (fun rb => (rb.x8, rb.x0))
        (fun p => x25519PublicKeyFromSecretSpec p.1 p.2 .full cl)
        (fun _ => Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
        (fun p => derive_public_key_bytes_sym_ok
          (x25519PublicKeyFromSecretSpec p.1 p.2 .full cl)
          (x25519PublicKeyFromSecretSpec_frameX16 p.1 p.2 .full cl)
          hpl.protoExtra hctx_extra
          (hmont.sym_x25519_pk_from_static_ok p.1 p.2 .full cl))
    exact pure_sepConj_elim_left fun ⟨hcl, hb1, hb2⟩ => pure_sepConj_intro_left ⟨rfl, rfl, hcl, hb1, hb2⟩ Entails.rfl
  have hdrop_abi : AbiCallOk onExit (pl.symAddr staticDropSym) ctx
      { stackNeed := 512
        pre := fun rb => dropPreFn cl (aapcs64GprVals 1 rb)
        post := fun rb rb' => dropPostFn (aapcs64GprVals 1 rb) (aapcs64GprVals 1 rb') } := by
    refine abiCallOk_of_forall_reg (fun rb => rb.x0)
      (fun ptr => x25519Drop32CallSpec 512 ptr cl)
      (fun _ => Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
      (fun ptr => hc25519.x25519_static_drop_ok (onExit := onExit) 512 ptr cl hctx_c25519)
    exact pure_sepConj_elim_left fun ⟨hcl, hbnd⟩ => pure_sepConj_intro_left ⟨rfl, hcl, hbnd⟩ Entails.rfl
  have hcc1 : cliKeygenKpGen_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  have hcc2 : cliKeygenKpGen_ccTable.lookup 2 = some (aapcs64Sret 1) := by decide
  have hcc3 : cliKeygenKpGen_ccTable.lookup 3 = some (aapcs64CallConv 1 1 0 0 false) := by decide
  refine arm64ExtSound_withCall_abiCallOk_gpr
    (arm64ExtSound_withCall_sret
      (arm64ExtSound_withCall_abiCallOk_gpr
        (arm64ExtSound_empty (kpGenSymAddr pl) cliKeygenKpGen_ccTable kpGenStackOf)
        hcc1 (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hfill_abi)
      hcc2 rfl (Nat.le_refl _) hderive_fn)
    hcc3 (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hdrop_abi

private theorem kpGenProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : KeygenCryptoPlacement pl) (dqTape : Dfrac) (nextPtr : BitVec 64)
    (tape cl : List (BitVec 8)) (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) :
    Arm64ProgLinked onExit ctx kpGenProg (kpGenExt pl dqTape nextPtr tape cl) kpGenStackOf .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded keyPairGenerateCoinsAtom pl :=
    Entails.trans hctx (by unfold KeygenCryptoLoadedCtx KeygenCryptoPrimaryCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded keyPairGenerateCoinsAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ AtomSep.emp)
      (atomVeneersLoaded_of_relocs fun r hr _ =>
        hpl.ven_keypair_none (by revert r hr; decide : r.offset ∈ keyPairGenCallOffs))
  have hcc0 : cliKeygenKpGen_ccTable.lookup 0 = some cliKeygenKpGen_cc := by decide
  refine arm64ProgLinked_add
    (arm64ProgLinked_empty (kpGenExt_sound hpl dqTape nextPtr tape cl hctx)) hcc0 ?_
  intro envCtx hSymAddr _ hConvs hCalls
  refine cliKeygenKpGen_lowerSoundWith onExit pl ctx envCtx 1920
    (fun d => kpGenStackOf d.sym) hcode hven (by decide) ?_
  intro desc calleeCc sig spec hmem hcc hsig hcall
  rcases (by simpa [cliKeygenKpGen_hints] using hmem :
    desc = cliKeygenKpGen_hints.callees[0] ∨
    desc = cliKeygenKpGen_hints.callees[1] ∨
    desc = cliKeygenKpGen_hints.callees[2]) with rfl | rfl | rfl
  · exact ⟨rfl, by simpa [cliKeygenKpGen_hints, kpGenExt, Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
      kpGenSymAddr, ratchetCoinsFillBytesSym] using hCalls 0 1 calleeCc sig spec hcc hsig hcall⟩
  · exact ⟨rfl, by simpa [cliKeygenKpGen_hints, kpGenExt, Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
      kpGenSymAddr, derivePublicKeyBytesSym] using hCalls 1 2 calleeCc sig spec hcc hsig hcall⟩
  · exact ⟨rfl, by simpa [cliKeygenKpGen_hints, kpGenExt, Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
      kpGenSymAddr, staticDropSym] using hCalls 2 3 calleeCc sig spec hcc hsig hcall⟩

/-- `keyPairGenerateCoinsAtom` satisfies `keyPairGenerateCoinsSpec`. -/
theorem keypair_generate_coins_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (_hpl : KeygenCryptoPlacement pl)
    (dqTape : Dfrac) (outPtr coinsPtr nextPtr : BitVec 64) (tape : List (BitVec 8))
    {stackNeed : Nat} (_hstack : 2048 ≤ stackNeed := by decide)
    (_hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr keyPairGenerateCoinsAtom.id) ctx
      (keyPairGenerateCoinsSpec pl dqTape outPtr coinsPtr nextPtr tape stackNeed) := by
  let raw : List (BitVec 8) := (coinsDraw tape 32).1
  have hraw32 : raw.length = 32 := coinsDraw_fst_length tape 32
  let clVec : List.Vector (BitVec 8) 32 := clampScalar ⟨raw, hraw32⟩
  let cl : List (BitVec 8) := clVec.toList
  have hcl32 : cl.length = 32 := clVec.toList_length
  have hcc0 : cliKeygenKpGen_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by decide
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64)
    (kpGenProg_linked _hpl dqTape nextPtr tape cl _hctx)
    (sym := 3) (ccId := 0) (nArgs := 2) (nRets := 1)
    hcc0 (Nat.le_trans (by decide : 2016 ≤ 2048) _hstack)
    (kpGenPreFn pl dqTape outPtr coinsPtr nextPtr tape)
    (kpGenPostFn pl dqTape outPtr nextPtr tape)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hxs
  match xs, hxs with
  | [x0, x1], _ =>
  dsimp only [kpGenPreFn]
  refine Entails.trans (by sep_cancel :
    (ctx ∗ ⌜x0 = outPtr ∧ x1 = coinsPtr ∧ outPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 64 ∗ CoinsState pl dqTape nextPtr tape) ⊢
    (⌜x0 = outPtr ∧ x1 = coinsPtr ∧ outPtr.toNat + 64 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 64 ∗ CoinsState pl dqTape nextPtr tape)) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hout_bnd⟩ => ?_
  subst hx0 hx1
  prog_inline
  intro ab _
  dsimp only [List.map]
  prog_alloca_split (ab 0) into [32, 32]
  prog_steps_block
  refine Entails.trans (Q := ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗
    (ptsTo (ab 0 + 32#64 + 16#64) .full (Arm64.leBytes128 0#128) ∗
     ptsTo (ab 0 + 32#64) .full (Arm64.leBytes128 0#128)) ∗
    CoinsState pl dqTape nextPtr tape ∗ ptsToUninit x0 64 ∗ ptsToUninit (ab 0) 32)
    (by sep_cancel) ?_
  refine pure_sepConj_elim_left fun hab_bnd => ?_
  have hab0_bnd : (ab 0).toNat + 32 ≤ 2 ^ 64 := by omega
  have hab32_bnd : (ab 0 + 32#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hout0_bnd : x0.toNat + 32 ≤ 2 ^ 64 := by omega
  have hout32_bnd : (x0 + 32#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hzero_uninit :
      (ptsTo (ab 0 + 32#64 + 16#64) .full (Arm64.leBytes128 0#128) ∗
       ptsTo (ab 0 + 32#64) .full (Arm64.leBytes128 0#128)) ⊢
      |==> ptsToUninit (ab 0 + 32#64) 32 := by
    have h1 := ptsTo_uninit_of_full (ab 0 + 32#64) (Arm64.leBytes128 0#128)
    have h2 := ptsTo_uninit_of_full (ab 0 + 32#64 + 16#64) (Arm64.leBytes128 0#128)
    rw [show (Arm64.leBytes128 0#128).length = 16 from rfl] at h1 h2
    rw [ptsToUninit_add (addr := ab 0 + 32#64) (m := 16) (n := 16) (by decide)]
    exact Entails.trans (by sep_cancel) (AtomSep.bupd_sep_pair h1 h2)
  refine wpProgOps_call_ext_gpr1_bupd (xs := [x1, ab 0 + 32#64, 32#64])
    (F := ptsToUninit x0 64 ∗ ptsToUninit (ab 0) 32)
    rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
          (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
            (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)))
    rfl rfl
    (by
      dsimp only [fillPreFn]
      refine Entails.trans (AtomSep.bupd_sep_pair hzero_uninit (AtomSep.bupd_intro _)) ?_
      refine AtomSep.bupd_mono (Entails.trans (Q :=
        (ptsToUninit (ab 0 + 32#64) 32 ∗ CoinsState pl dqTape nextPtr tape) ∗
        ptsToUninit x0 64 ∗ ptsToUninit (ab 0) 32) (by sep_cancel) ?_)
      exact sepConj_mono (pure_sepConj_intro_left ⟨rfl, hab32_bnd⟩ Entails.rfl) Entails.rfl)
    ?_
  intro r0
  dsimp only [fillPostFn]
  rcases clamp_split32 hraw32 with ⟨b0, mid30, b31, hmid30, hraw_eq, hcl_eq⟩
  have hraw_pts : ptsTo (ab 0 + 32#64) .full raw =
      (ptsToU8 (ab 0 + 32#64) .full b0 ∗
       ptsTo (ab 0 + 32#64 + 1#64) .full mid30 ∗
       ptsToU8 (ab 0 + 63#64) .full b31) := by
    rw [hraw_eq, ptsTo_split_1_30_1 _ b0 mid30 b31 hmid30,
      show ab 0 + 32#64 + 31#64 = ab 0 + 63#64 by bv_omega]
  rw [show (coinsDraw tape 32).1 = raw from rfl, hraw_pts]
  prog_steps_block
  rw [clamp_bfxil_v5 b31, clamp_and_f8_v5 b0]
  let tailRest : SepProp :=
    ptsTo nextPtr dqTape (tape.take (min tape.length 32)) ∗
    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 32)) (tape.drop (min tape.length 32))
  have hcl_pts :
      (ptsTo (ab 0 + 63#64) .full (Val.encodeLE .w8 (.int .w8 ((b31 &&& 0x7f#8) ||| 0x40#8))) ∗
       ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w8 (.int .w8 (b0 &&& 0xf8#8))) ∗
       ptsTo (ab 0 + 32#64 + 1#64) .full mid30) ⊢
      ptsTo (ab 0 + 32#64) .full cl := by
    dsimp only [cl, clVec, Val.encodeLE]
    rw [hcl_eq, ptsTo_split_1_30_1 _ (b0 &&& 0xf8#8) mid30 ((b31 &&& 0x7f#8) ||| 0x40#8) hmid30,
      show ab 0 + 32#64 + 31#64 = ab 0 + 63#64 by bv_omega]
    sep_cancel
  refine Entails.trans
    (Q := (ptsTo (ab 0 + 63#64) .full (Val.encodeLE .w8 (.int .w8 ((b31 &&& 0x7f#8) ||| 0x40#8))) ∗
           ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w8 (.int .w8 (b0 &&& 0xf8#8))) ∗
           ptsTo (ab 0 + 32#64 + 1#64) .full mid30) ∗
          (tailRest ∗ ptsToUninit x0 64 ∗ ptsToUninit (ab 0) 32))
    (by dsimp only [tailRest]; sep_cancel)
    (Entails.trans (sepConj_mono hcl_pts Entails.rfl) ?_)
  rw [ptsTo_32_split_16 (ab 0 + 32#64) .full hcl32]
  prog_steps_block
  dsimp only [Val.encodeLE]
  rw [ptsToUninit_add (addr := x0) (m := 32) (n := 32) (by decide),
      ptsTo_32_merge_16_prefix (ab 0) .full hcl32,
      ← ptsTo_32_split_16 (ab 0 + 32#64) .full hcl32]
  refine wpProgOps_call_ext_sret (xs := [ab 0]) (sretPtr := x0)
    (F := ptsToUninit (x0 + 32#64) 32 ∗ ptsTo (ab 0 + 32#64) .full cl ∗ tailRest)
    rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
          (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
    rfl rfl
    (by
      dsimp only [deriveCallSpec, List.map]
      refine Entails.trans (Q :=
        (ptsToUninit x0 32 ∗ ptsTo (ab 0) .full cl) ∗
        ptsToUninit (x0 + 32#64) 32 ∗ ptsTo (ab 0 + 32#64) .full cl ∗ tailRest)
        (by sep_cancel) ?_
      exact sepConj_mono (pure_sepConj_intro_left ⟨hcl32, hout0_bnd, hab0_bnd⟩ Entails.rfl) Entails.rfl)
    ?_
  dsimp only [deriveCallSpec, List.map]
  rw [ptsTo_32_split_16 (ab 0) .full hcl32]
  prog_steps_block
  rw [ptsTo_32_merge_16_prefix (x0 + 32#64) .full hcl32,
      ← ptsTo_32_split_16 (ab 0) .full hcl32]
  let pubBytes : List (BitVec 8) :=
    VerifiedLibraries.Common.natToLeBytes 32
      (LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs.edToMontU
        (VerifiedLibraries.Common.edSmul
          (VerifiedLibraries.Common.clampScalar cl)
          VerifiedLibraries.Common.edBasepoint))
  refine wpProgOps_call_ext_gpr1 (xs := [ab 0])
    (F := ptsTo x0 .full pubBytes ∗ ptsTo (x0 + 32#64) .full cl ∗
          ptsTo (ab 0 + 32#64) .full cl ∗ tailRest)
    rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
    rfl rfl
    (by
      dsimp only [dropPreFn]
      refine Entails.trans (Q :=
        ptsTo (ab 0) .full cl ∗ ptsTo x0 .full pubBytes ∗ ptsTo (x0 + 32#64) .full cl ∗
        ptsTo (ab 0 + 32#64) .full cl ∗ tailRest)
        (by dsimp only [pubBytes]; sep_cancel) ?_
      exact sepConj_mono (pure_sepConj_intro_left ⟨hcl32, hab0_bnd⟩ Entails.rfl) Entails.rfl)
    ?_
  intro r1
  dsimp only [dropPostFn]
  have hkp :
      (ptsTo x0 .full pubBytes ∗ ptsTo (x0 + 32#64) .full cl) ⊢
      KeyPairAt x0 .full (keyPairFromTape tape) := by
    rw [show pubBytes = CryptoGames.RFC7748.x25519Pubkey cl from (x25519Pubkey_eq_edBasepoint cl).symm]
    unfold KeyPairAt PublicKeyAt PrivateKeyAt keyPairFromTape
    exact pure_sepConj_intro_left hout_bnd
      (sepConj_mono
        (pure_sepConj_intro_left hout0_bnd Entails.rfl)
        (pure_sepConj_intro_left hout32_bnd Entails.rfl))
  refine Entails.trans
    (Q := (ptsTo x0 .full pubBytes ∗ ptsTo (x0 + 32#64) .full cl) ∗
          (ptsToUninit (ab 0) 32 ∗ ptsTo (ab 0 + 32#64) .full cl ∗ tailRest))
    (by sep_cancel) (Entails.trans (sepConj_mono hkp Entails.rfl) ?_)
  prog_steps_block
  prog_reclaim

/-- Symbol-addressed `KeyPair::generate::<Coins>` contract (`0-sorry` wrapper). -/
theorem keypair_generate_coins_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : KeygenCryptoPlacement pl)
    (dqTape : Dfrac) (outPtr coinsPtr nextPtr : BitVec 64) (tape : List (BitVec 8))
    {stackNeed : Nat} (hstack : 2048 ≤ stackNeed := by decide)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr keyPairGenerateCoinsSym) ctx
      (keyPairGenerateCoinsSpec pl dqTape outPtr coinsPtr nextPtr tape stackNeed) := by
  rw [hpl.sym_keypair_generate]
  exact keypair_generate_coins_atom_ok hpl dqTape outPtr coinsPtr nextPtr tape hstack hctx

end LibsignalBinary.Proofs.Cli.KeygenKeyPairGen
