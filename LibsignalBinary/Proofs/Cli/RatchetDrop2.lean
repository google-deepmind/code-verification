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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5RatchetDrop2Decomp
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# CLI Ratchet Drop Glue — Part 2 (`drop_in_place<CiphertextMessage>`)

ProofLib V5 (`v0.92.0`) verification of `drop_in_place<CiphertextMessage>` (`248` B)
against `GeneratedLean.VDec.CliV5RatchetDrop2Decomp`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Cli.RatchetDrop2

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent Entails
  emp ptsTo ptsToUninit ptsToU8 ptsToU32 ptsToU64
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord RustVecU8Own RustBoxSliceOwn OptBoxSliceOwn PublicKeyAt IdentityKeyAt
  SignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement CliHrmLoadedCtx CliRatchetDecryptLoadedCtx cliHrmLoadedCtx_to_ratchetDecrypt
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CiphertextMessageVal CiphertextMessageOwn PreKeySignalMessageOwn
  OptPreKeyIdAt OptKyberPayloadOwn
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (dropCiphertextAtom rd_ctx_drop_ciphertext_code)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec dealloc_no_refund_in_hrm_ctx ofNat64_toNat
)

public section

@[expose] def dropGlueCiphertextSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (cm : CiphertextMessageVal) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr⌝ ∗ CiphertextMessageOwn block selfPtr .full cm ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 248 ∗ heap physAvail slotsAvail

end

private theorem bupd_uninit_u64 (p : BitVec 64) (v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 :=
  ProofLib.Arm64.V5.ptsToU64_to_uninit p v

private theorem rustBoxSliceOwn_unfold (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (q : Dfrac) (bs : List (BitVec 8)) (hq : q = .full := by rfl) :
    RustBoxSliceOwn block p q bs ⊢
      AtomSep.sepExists fun bufPtr =>
        ⌜p.toNat + 16 ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧
            bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
          ptsToU64 p q bufPtr ∗
          ptsToU64 (p + 8#64) q (BitVec.ofNat 64 bs.length) ∗
          if bs.length = 0 then emp else ptsTo bufPtr q bs ∗ block bufPtr bs.length := by
  subst hq; dsimp only [RustBoxSliceOwn]; simp only [↓reduceIte]; exact Entails.rfl

private theorem bupd_uninit_u32 (p : BitVec 64) (v : BitVec 32) :
    ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 :=
  ProofLib.Arm64.V5.ptsToU32_to_uninit p v

private theorem bupd_uninit_u8 (p : BitVec 64) (v : BitVec 8) :
    ptsToU8 p .full v ⊢ |==> ptsToUninit p 1 :=
  AtomSep.stackFrame_ptsTo_to_uninit_len (by simp)

private theorem bupd_uninit_bytes {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n :=
  AtomSep.stackFrame_ptsTo_to_uninit_len hlen

private theorem bupd_uninit_pair64 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) ⊢ |==> ptsToUninit p 16 := by
  ipm enter as [h0, h1]
  ipm update u0 consuming h0 by (bupd_uninit_u64 p a)
  ipm update u1 consuming h1 by (bupd_uninit_u64 (p + 8#64) b)
  ipm have u := combine [u0, u1]
  ipm update intro
  ipm goal exact u

private theorem bupd_uninit_triple64 (p a b c : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗ ptsToU64 (p + 16#64) .full c) ⊢
      |==> ptsToUninit p 24 := by
  ipm enter as [h0, h1, h2]
  ipm update u0 consuming h0 by (bupd_uninit_u64 p a)
  ipm update u1 consuming h1 by (bupd_uninit_u64 (p + 8#64) b)
  ipm update u2 consuming h2 by (bupd_uninit_u64 (p + 16#64) c)
  ipm have u01 := combine [u0, u1]
  ipm have u := combine [u01, u2]
  ipm update intro
  ipm goal exact u

private theorem bupd_uninit_u32_u32_u8_pad7 (p : BitVec 64) (a b : BitVec 32) (c : BitVec 8)
    {pad : List (BitVec 8)} (hpad : pad.length = 7) :
    (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b ∗
      ptsToU8 (p + 8#64) .full c ∗ ptsTo (p + 9#64) .full pad) ⊢ |==> ptsToUninit p 16 := by
  ipm enter as [h0, h1, h2, h3]
  ipm update u0 consuming h0 by (bupd_uninit_u32 p a)
  ipm update u1 consuming h1 by (bupd_uninit_u32 (p + 4#64) b)
  ipm update u2 consuming h2 by (bupd_uninit_u8 (p + 8#64) c)
  ipm update u3 consuming h3 by (bupd_uninit_bytes hpad)
  ipm have u01 := combine [u0, u1]
  ipm have u012 := combine [u01, u2]
  ipm have u := combine [u012, u3]
  ipm update intro
  ipm goal exact u

private theorem bupd_uninit_opt_pre_key_id (p : BitVec 64) (opt : Option (BitVec 32)) :
    OptPreKeyIdAt p .full opt ⊢ |==> ptsToUninit p 8 := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt]
    ipm enter as [exists tail4, [pure hp, h0, h1]]
    ipm update u0 consuming h0 by (bupd_uninit_u32 p 0#32)
    ipm update u1 consuming h1 by (bupd_uninit_bytes hp.2)
    ipm have u := combine [u0, u1]
    ipm update intro
    ipm goal exact u
  | some id =>
    dsimp only [OptPreKeyIdAt]
    ipm enter as [pure _, h0, h1]
    ipm update u0 consuming h0 by (bupd_uninit_u32 p 1#32)
    ipm update u1 consuming h1 by (bupd_uninit_u32 (p + 4#64) id)
    ipm have u := combine [u0, u1]
    ipm update intro
    ipm goal exact u

private theorem bupd_uninit_pk (p : BitVec 64) (pk : CryptoGames.LibsignalSession.PublicKey) :
    PublicKeyAt p .full pk ⊢ |==> ptsToUninit p 32 := by
  dsimp only [PublicKeyAt]
  ipm enter as [pure _, h0]
  have hlen : pk.bytes.toList.length = 32 := pk.bytes.property
  ipm update u0 consuming h0 by (bupd_uninit_bytes hlen)
  ipm update intro
  ipm goal exact u0

private theorem bupd_uninit_ik (p : BitVec 64) (ik : CryptoGames.LibsignalSession.IdentityKey) :
    IdentityKeyAt p .full ik ⊢ |==> ptsToUninit p 32 :=
  bupd_uninit_pk p ik.publicKey

private theorem bupd_uninit_opt_box_none (p : BitVec 64) {tail : List (BitVec 8)}
    (ht : tail.length = 8) :
    (ptsToU64 p .full 0#64 ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p 16 := by
  ipm enter as [h0, h1]
  ipm update u0 consuming h0 by (bupd_uninit_u64 p 0#64)
  ipm update u1 consuming h1 by (bupd_uninit_bytes ht)
  ipm have u := combine [u0, u1]
  ipm update intro
  ipm goal exact u

private theorem bupd_uninit_opt_kyber_none (p : BitVec 64) {tail : List (BitVec 8)}
    (ht : tail.length = 16) :
    (ptsToU64 p .full 0#64 ∗ ptsTo (p + 8#64) .full tail) ⊢ |==> ptsToUninit p 24 := by
  ipm enter as [h0, h1]
  ipm update u0 consuming h0 by (bupd_uninit_u64 p 0#64)
  ipm update u1 consuming h1 by (bupd_uninit_bytes ht)
  ipm have u := combine [u0, u1]
  ipm update intro
  ipm goal exact u

private theorem bupd_uninit_opt_kyber_some (p kPtr kLen : BitVec 64) (kId : BitVec 32)
    {pad : List (BitVec 8)} (hp : pad.length = 4) :
    (ptsToU64 p .full kPtr ∗ ptsToU64 (p + 8#64) .full kLen ∗
      ptsToU32 (p + 16#64) .full kId ∗ ptsTo (p + 20#64) .full pad) ⊢
      |==> ptsToUninit p 24 := by
  ipm enter as [h0, h1, h2, h3]
  ipm update u01 consuming [h0, h1] by (bupd_uninit_pair64 p kPtr kLen)
  ipm update u2 consuming h2 by (bupd_uninit_u32 (p + 16#64) kId)
  ipm update u3 consuming h3 by (bupd_uninit_bytes hp)
  ipm have u012 := combine [u01, u2]
  ipm have u := combine [u012, u3]
  ipm update intro
  ipm goal exact u

private theorem bupd_uninit_box_for_dealloc (block : BitVec 64 → Nat → SepProp)
    (buf : BitVec 64) (bs : List (BitVec 8)) (hlt : bs.length < 2 ^ 64) :
    (ptsTo buf .full bs ∗ block buf bs.length) ⊢
      |==> (ptsToUninit buf (BitVec.ofNat 64 bs.length).toNat ∗
        block buf (BitVec.ofNat 64 bs.length).toNat) := by
  rw [ofNat64_toNat hlt]
  ipm enter as [h0, h1]
  ipm update u0 consuming h0 by (bupd_uninit_bytes rfl)
  ipm update intro
  ipm frame!

private theorem bupd_uninit_vec_for_dealloc (block : BitVec 64 → Nat → SepProp)
    (buf : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hlt : cap < 2 ^ 64) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
      block buf cap) ⊢
      |==> (ptsToUninit buf (BitVec.ofNat 64 cap).toNat ∗
        block buf (BitVec.ofNat 64 cap).toNat) := by
  rw [ofNat64_toNat hlt]
  ipm enter as [h0, h1, h2]
  ipm update u0 consuming h0 by (bupd_uninit_bytes rfl)
  ipm have u := combine [u0, h1]
  have hadd : bs.length + (cap - bs.length) = cap := by omega
  rw [hadd]
  ipm update intro
  ipm frame!

private theorem dealloc_poly_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pa sa : Nat) (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      { stackNeed := m.freeStackNeed
        pre := fun rb =>
          ⌜rb.x0 = rb.x0 ∧ rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 rb.x1.toNat ∗
          m.Block rb.x0 rb.x1.toNat ∗ m.Heap pa sa
        post := fun _ _ => m.Heap pa sa } :=
  fun rb0 hsp hcap =>
    dealloc_no_refund_in_hrm_ctx m rb0.x0 rb0.x1.toNat pa sa hpl hrt hm rb0 hsp hcap

private theorem slt_zero_of_lt_pow63 {cap : Nat} (h63 : cap < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 cap) 0#64 = false := by
  cases hb : BitVec.slt (BitVec.ofNat 64 cap) 0#64
  · rfl
  · exfalso
    have hlt := BitVec.slt_iff_toInt_lt.mp hb
    have hto : (BitVec.ofNat 64 cap).toInt = (cap : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]
      have htn : (BitVec.ofNat 64 cap).toNat = cap := ofNat64_toNat (by omega)
      rw [htn, ite_eq_left (by omega)]
    have hz : (0#64 : BitVec 64).toInt = 0 := by decide +kernel
    omega

private theorem ofNat64_beq_zero_iff {n : Nat} (h63 : n < 2 ^ 63) :
    (BitVec.ofNat 64 n == 0#64) = decide (n = 0) := by
  by_cases hn : n = 0
  · subst hn; rfl
  · simp only [hn, decide_false]
    refine beq_false_of_ne fun heq => hn ?_
    have := congrArg BitVec.toNat heq
    simpa [ofNat64_toNat (show n < 2 ^ 64 by omega)] using this

private theorem merge_signal_bupd_uninit (x0 : BitVec 64) :
    ((|==> ptsToUninit x0 8) ∗ (|==> ptsToUninit (x0 + 8#64) 24) ∗
      (|==> ptsToUninit (x0 + 0x20#64) 16) ∗ (|==> ptsToUninit (x0 + 0x30#64) 16) ∗
      (|==> ptsToUninit (x0 + 0x40#64) 32) ∗ (|==> ptsToUninit (x0 + 0x60#64) 16) ∗
      (|==> ptsToUninit (x0 + 0x70#64) 16) ∗ (|==> ptsToUninit (x0 + 0x80#64) 120)) ⊢
      |==> ptsToUninit x0 248 := by
  ipm enter as [b0, b1, b2, b3, b4, b5, b6, b7]
  ipm update u0 from hyp b0
  ipm update u1 from hyp b1
  ipm update u2 from hyp b2
  ipm update u3 from hyp b3
  ipm update u4 from hyp b4
  ipm update u5 from hyp b5
  ipm update u6 from hyp b6
  ipm update u7 from hyp b7
  ipm have a1 := combine [u0, u1]
  ipm have a2 := combine [a1, u2]
  ipm have a3 := combine [a2, u3]
  ipm have a4 := combine [a3, u4]
  ipm have a5 := combine [a4, u5]
  ipm have a6 := combine [a5, u6]
  ipm have a7 := combine [a6, u7]
  ipm update intro
  ipm goal exact a7

private theorem merge_prekey_bupd_uninit (x0 : BitVec 64) :
    ((|==> ptsToUninit x0 24) ∗ (|==> ptsToUninit (x0 + 0x18#64) 16) ∗
      (|==> ptsToUninit (x0 + 0x28#64) 16) ∗ (|==> ptsToUninit (x0 + 0x38#64) 32) ∗
      (|==> ptsToUninit (x0 + 0x58#64) 16) ∗ (|==> ptsToUninit (x0 + 0x68#64) 16) ∗
      (|==> ptsToUninit (x0 + 0x78#64) 8) ∗ (|==> ptsToUninit (x0 + 0x80#64) 16) ∗
      (|==> ptsToUninit (x0 + 0x90#64) 24) ∗ (|==> ptsToUninit (x0 + 0xa8#64) 32) ∗
      (|==> ptsToUninit (x0 + 0xc8#64) 32) ∗ (|==> ptsToUninit (x0 + 0xe8#64) 16)) ⊢
      |==> ptsToUninit x0 248 := by
  ipm enter as [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]
  ipm update u0 from hyp b0
  ipm update u1 from hyp b1
  ipm update u2 from hyp b2
  ipm update u3 from hyp b3
  ipm update u4 from hyp b4
  ipm update u5 from hyp b5
  ipm update u6 from hyp b6
  ipm update u7 from hyp b7
  ipm update u8 from hyp b8
  ipm update u9 from hyp b9
  ipm update u10 from hyp b10
  ipm update u11 from hyp b11
  ipm have a1 := combine [u0, u1]
  ipm have a2 := combine [a1, u2]
  ipm have a3 := combine [a2, u3]
  ipm have a4 := combine [a3, u4]
  ipm have a5 := combine [a4, u5]
  ipm have a6 := combine [a5, u6]
  ipm have a7 := combine [a6, u7]
  ipm have a8 := combine [a7, u8]
  ipm have a9 := combine [a8, u9]
  ipm have a10 := combine [a9, u10]
  ipm have a11 := combine [a10, u11]
  ipm update intro
  ipm goal exact a11

private theorem abiCallOk_bupd_post {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AtomSep.AbiFlavor}
    (h : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := spec.pre
        post := fun rb rb' => |==> spec.post rb rb' } flavor) :
    AbiCallOk onExit entry ctx spec flavor := by
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  refine AtomSep.Reaches.bupd_post ?_
  refine AtomSep.Reaches.conseq (Entails.refl _) (fun _ => ?_) (h rb cap hsp hcap)
  ipm enter as [pure hpc, exists rb', [pure hcs, hregs, hstk, hpost]]
  ipm update hp from hyp hpost
  ipm update intro
  ipm goal split
  · exact hpc
  · ipm goal exists rb'
    ipm goal split
    · exact hcs
    · ipm frame!

private def drop2DeallocCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pa sa : Nat) (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    ProofLib.Arm64.V5.Arm64ExtCallee onExit ctx
      GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_ccTable .sysv :=
  ProofLib.Arm64.V5.Arm64ExtCallee.ofAbiCallOk 0 1 3 0 (pl.symAddr rustDeallocSym)
    (fun xs => match xs with
      | [ptr, sz, _] =>
        ⌜ptr = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr sz.toNat ∗ m.Block ptr sz.toNat ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ _ => m.Heap pa sa)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (dealloc_poly_ok m pa sa hpl hrt hm)
    (hCc := by decide +kernel)

private theorem drop_ciphertext_signal_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (x0 : BitVec 64) (sm : SignalMessage) (addrs : Option (List (BitVec 8))) (pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5 in
    (ctx ∗ CiphertextMessageOwn m.Block x0 .full (.signal sm addrs) ∗ m.Heap pa sa) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf 1 0
          GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_l2
          (FrameChunksAbLayout
            GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_hints.frameSize
            GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_hints.chunks))
        (Arm64ExtCallee.envCtxOf 1 (pl.atomAddr dropCiphertextAtom.id)
          [drop2DeallocCallee m pa sa hpl hrt hm])
        { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 [Val.int .w64 x0]
        (fun rets => matchGprList 0 rets fun _ => |==> (ptsToUninit x0 248 ∗ m.Heap pa sa)) := by
  open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5 in
  prog_inline
  intro ab _
  let bctx : MidBlockCtx arm64V4Arch .erased :=
    { prog := Arm64ExtCallee.progOf 1 0
        GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_l2
        (FrameChunksAbLayout
          GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_hints.frameSize
          GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_hints.chunks)
      ext := Arm64ExtCallee.envCtxOf 1 (pl.atomAddr dropCiphertextAtom.id)
        [drop2DeallocCallee m pa sa hpl hrt hm]
      cfg := { tlsBase := 0#64 }
      onExit := fun o _ => onExit o
      fn := GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_l2
      ab := ab
      post := fun rets => matchGprList 0 rets fun _ => |==> (ptsToUninit x0 248 ∗ m.Heap pa sa) }
  -- Block 28: drop sm.serialized -> Block 32 / Block 29
  have hblk28 :
      (ctx ∗ (|==> ptsToUninit x0 8) ∗ (|==> ptsToUninit (x0 + 8#64) 24) ∗
        (|==> ptsToUninit (x0 + 0x20#64) 16) ∗
        RustBoxSliceOwn m.Block (x0 + 0x30#64) .full sm.serialized ∗
        (|==> ptsToUninit (x0 + 0x40#64) 32) ∗ (|==> ptsToUninit (x0 + 0x60#64) 16) ∗
        (|==> ptsToUninit (x0 + 0x70#64) 16) ∗ (|==> ptsToUninit (x0 + 0x80#64) 120) ∗
        m.Heap pa sa) ⊢ bctx.wpBlk 28 [Val.int .w64 x0] := by
    ipm enter as [hC, b0, b1, b2, hSer, b4, b5, b6, b7, hH]
    ipm have [exists sPtr, [pure hsP, hSPtr, hSLen, hSBuf]] consuming hSer by
      (rustBoxSliceOwn_unfold m.Block (x0 + 0x30#64) .full sm.serialized)
    have ha38 : x0 + 0x30#64 + 8#64 = x0 + 0x38#64 := by bv_omega
    rw [ha38]
    by_cases hs0 : sm.serialized.length = 0
    · simp only [hs0, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block; prog_enter; prog_steps_block)
      dsimp only [bctx, matchGprList]
      rw [← ha38]
      ipm have b3 consuming [hSPtr, hSLen] by (bupd_uninit_pair64 (x0 + 0x30#64) sPtr 0#64)
      ipm update uAll consuming [b0, b1, b2, b3, b4, b5, b6, b7] by (merge_signal_bupd_uninit x0)
      ipm update intro
      ipm frame!
    · simp only [hs0, ↓reduceIte]
      ipm have [hSBytes, hSBlk] from hyp hSBuf
      have hne : (BitVec.ofNat 64 sm.serialized.length == 0#64) = false := by
        rw [ofNat64_beq_zero_iff hsP.2.1]; simp [hs0]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      ipm update [uSBytes, hSBlk'] consuming [hSBytes, hSBlk] by
        (bupd_uninit_box_for_dealloc m.Block sPtr sm.serialized (by omega))
      rw [← ha38]
      ipm have b3 consuming [hSPtr, hSLen] by
        (bupd_uninit_pair64 (x0 + 0x30#64) sPtr (BitVec.ofNat 64 sm.serialized.length))
      v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hsP.2.2.1⟩)
      dsimp only [bctx, matchGprList]
      ipm update uAll consuming [b0, b1, b2, b3, b4, b5, b6, b7] by (merge_signal_bupd_uninit x0)
      ipm update intro
      ipm frame!
  -- Block 25: drop addrs -> Block 28
  have hblk25 :
      (ctx ∗ (|==> ptsToUninit x0 8) ∗ (|==> ptsToUninit (x0 + 8#64) 24) ∗
        (|==> ptsToUninit (x0 + 0x20#64) 16) ∗
        RustBoxSliceOwn m.Block (x0 + 0x30#64) .full sm.serialized ∗
        (|==> ptsToUninit (x0 + 0x40#64) 32) ∗
        OptBoxSliceOwn m.Block (x0 + 0x60#64) .full addrs ∗
        (|==> ptsToUninit (x0 + 0x70#64) 16) ∗ (|==> ptsToUninit (x0 + 0x80#64) 120) ∗
        m.Heap pa sa) ⊢ bctx.wpBlk 25 [Val.int .w64 x0] := by
    cases addrs with
    | none =>
      dsimp only [OptBoxSliceOwn]
      ipm enter as [hC, b0, b1, b2, hSer, b4, hA, b6, b7, hH]
      ipm have [exists atail, [pure hat, hAPtr, hATail]] from hyp hA
      v5_ipm_do (prog_enter; prog_steps_block)
      ipm have b5 consuming [hAPtr, hATail] by (bupd_uninit_opt_box_none (x0 + 0x60#64) hat.2)
      v5_ipm_apply hblk28
    | some abs =>
      dsimp only [OptBoxSliceOwn]
      ipm enter as [hC, b0, b1, b2, hSer, b4, hA, b6, b7, hH]
      ipm have [exists aPtr, [pure haP, hAPtr, hALen, hABuf]] consuming hA by
        (rustBoxSliceOwn_unfold m.Block (x0 + 0x60#64) .full abs)
      have ha68 : x0 + 0x60#64 + 8#64 = x0 + 0x68#64 := by bv_omega
      rw [ha68]
      have hanz : (aPtr == 0#64) = false := beq_false_of_ne haP.2.2.1
      by_cases ha0 : abs.length = 0
      · simp only [ha0, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [hanz]; simp only [Bool.false_eq_true, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [← ha68]
        ipm have b5 consuming [hAPtr, hALen] by (bupd_uninit_pair64 (x0 + 0x60#64) aPtr 0#64)
        v5_ipm_apply hblk28
      · simp only [ha0, ↓reduceIte]
        ipm have [hABytes, hABlk] from hyp hABuf
        have hne : (BitVec.ofNat 64 abs.length == 0#64) = false := by
          rw [ofNat64_beq_zero_iff haP.2.1]; simp [ha0]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [hanz]; simp only [Bool.false_eq_true, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        ipm update [uABytes, hABlk'] consuming [hABytes, hABlk] by
          (bupd_uninit_box_for_dealloc m.Block aPtr abs (by omega))
        rw [← ha68]
        ipm have b5 consuming [hAPtr, hALen] by
          (bupd_uninit_pair64 (x0 + 0x60#64) aPtr (BitVec.ofNat 64 abs.length))
        v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, haP.2.2.1⟩)
        v5_ipm_do prog_term
        v5_ipm_apply hblk28
  -- Block 23: drop sm.pqRatchet -> Block 25
  have hblk23 :
      (ctx ∗ (|==> ptsToUninit x0 8) ∗ RustVecU8Own m.Block (x0 + 8#64) .full sm.pqRatchet ∗
        (|==> ptsToUninit (x0 + 0x20#64) 16) ∗
        RustBoxSliceOwn m.Block (x0 + 0x30#64) .full sm.serialized ∗
        (|==> ptsToUninit (x0 + 0x40#64) 32) ∗
        OptBoxSliceOwn m.Block (x0 + 0x60#64) .full addrs ∗
        (|==> ptsToUninit (x0 + 0x70#64) 16) ∗ (|==> ptsToUninit (x0 + 0x80#64) 120) ∗
        m.Heap pa sa) ⊢ bctx.wpBlk 23 [Val.int .w64 x0] := by
    ipm enter as [hC, b0, hPq, b2, hSer, b4, hA, b6, b7, hH]
    dsimp only [RustVecU8Own]
    ipm have [exists pqCap, [exists pqPtr, [pure hpqP, hPqCap, hPqPtr, hPqLen, hPqBuf]]] from hyp hPq
    have ha10 : x0 + 8#64 + 8#64 = x0 + 0x10#64 := by bv_omega
    have ha18 : x0 + 8#64 + 16#64 = x0 + 0x18#64 := by bv_omega
    rw [ha10, ha18]
    by_cases hpq0 : pqCap = 0
    · simp only [hpq0, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [← ha10, ← ha18]
      ipm have b1 consuming [hPqCap, hPqPtr, hPqLen] by
        (bupd_uninit_triple64 (x0 + 8#64) 0#64 pqPtr (BitVec.ofNat 64 sm.pqRatchet.length))
      v5_ipm_apply hblk25
    · simp only [hpq0, ↓reduceIte]
      ipm have [hPqBytes, hPqRem, hPqBlk] from hyp hPqBuf
      have hne : (BitVec.ofNat 64 pqCap == 0#64) = false := by
        rw [ofNat64_beq_zero_iff hpqP.2.2.1]; simp [hpq0]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      ipm update [uPqBuf, hPqBlk'] consuming [hPqBytes, hPqRem, hPqBlk] by
        (bupd_uninit_vec_for_dealloc m.Block pqPtr sm.pqRatchet pqCap hpqP.2.1 (by omega))
      rw [← ha10, ← ha18]
      ipm have b1 consuming [hPqCap, hPqPtr, hPqLen] by
        (bupd_uninit_triple64 (x0 + 8#64) (BitVec.ofNat 64 pqCap) pqPtr (BitVec.ofNat 64 sm.pqRatchet.length))
      v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hpqP.2.2.2.1⟩)
      v5_ipm_do prog_term
      v5_ipm_apply hblk25
  -- Block 21: drop sm.ciphertext -> Block 23
  have hblk21 :
      (ctx ∗ (|==> ptsToUninit x0 8) ∗ RustVecU8Own m.Block (x0 + 8#64) .full sm.pqRatchet ∗
        RustBoxSliceOwn m.Block (x0 + 0x20#64) .full sm.ciphertext ∗
        RustBoxSliceOwn m.Block (x0 + 0x30#64) .full sm.serialized ∗
        (|==> ptsToUninit (x0 + 0x40#64) 32) ∗
        OptBoxSliceOwn m.Block (x0 + 0x60#64) .full addrs ∗
        (|==> ptsToUninit (x0 + 0x70#64) 16) ∗ (|==> ptsToUninit (x0 + 0x80#64) 120) ∗
        m.Heap pa sa) ⊢ bctx.wpBlk 21 [Val.int .w64 x0] := by
    ipm enter as [hC, b0, hPq, hCt, hSer, b4, hA, b6, b7, hH]
    ipm have [exists ctPtr, [pure hctP, hCtPtr, hCtLen, hCtBuf]] consuming hCt by
      (rustBoxSliceOwn_unfold m.Block (x0 + 0x20#64) .full sm.ciphertext)
    have ha28 : x0 + 0x20#64 + 8#64 = x0 + 0x28#64 := by bv_omega
    rw [ha28]
    by_cases hct0 : sm.ciphertext.length = 0
    · simp only [hct0, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [← ha28]
      ipm have b2 consuming [hCtPtr, hCtLen] by (bupd_uninit_pair64 (x0 + 0x20#64) ctPtr 0#64)
      v5_ipm_apply hblk23
    · simp only [hct0, ↓reduceIte]
      ipm have [hCtBytes, hCtBlk] from hyp hCtBuf
      have hne : (BitVec.ofNat 64 sm.ciphertext.length == 0#64) = false := by
        rw [ofNat64_beq_zero_iff hctP.2.1]; simp [hct0]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      ipm update [uCtBytes, hCtBlk'] consuming [hCtBytes, hCtBlk] by
        (bupd_uninit_box_for_dealloc m.Block ctPtr sm.ciphertext (by omega))
      rw [← ha28]
      ipm have b2 consuming [hCtPtr, hCtLen] by
        (bupd_uninit_pair64 (x0 + 0x20#64) ctPtr (BitVec.ofNat 64 sm.ciphertext.length))
      v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hctP.2.2.1⟩)
      v5_ipm_do prog_term
      v5_ipm_apply hblk23
  -- Entry Block 0 -> Block 21
  dsimp only [CiphertextMessageOwn, SignalMessageOwn]
  ipm enter as [hC, hCm, hH]
  ipm have [exists tail120, [pure htail, hTag, hSm, hTail]] from hyp hCm
  ipm have [exists pad7, [pure hpad, hPq, hCt, hSer, hRk, hAddrs, hCnt, hPc, hMv, hPad]] from hyp hSm
  have ha20 : x0 + 8#64 + 0x18#64 = x0 + 0x20#64 := by bv_omega
  have ha30 : x0 + 8#64 + 0x28#64 = x0 + 0x30#64 := by bv_omega
  have ha40 : x0 + 8#64 + 0x38#64 = x0 + 0x40#64 := by bv_omega
  have ha60 : x0 + 8#64 + 0x58#64 = x0 + 0x60#64 := by bv_omega
  have ha70 : x0 + 8#64 + 0x68#64 = x0 + 0x70#64 := by bv_omega
  have ha74 : x0 + 8#64 + 0x6c#64 = x0 + 0x74#64 := by bv_omega
  have ha78 : x0 + 8#64 + 0x70#64 = x0 + 0x78#64 := by bv_omega
  have ha79 : x0 + 8#64 + 0x71#64 = x0 + 0x79#64 := by bv_omega
  rw [ha20, ha30, ha40, ha60, ha70, ha74, ha78, ha79]
  ipm have b7 consuming hTail by (bupd_uninit_bytes htail.2)
  ipm have b4 consuming hRk by (bupd_uninit_pk (x0 + 0x40#64) sm.senderRatchetKey)
  have h70_4 : x0 + 0x70#64 + 4#64 = x0 + 0x74#64 := by bv_omega
  have h70_8 : x0 + 0x70#64 + 8#64 = x0 + 0x78#64 := by bv_omega
  have h70_9 : x0 + 0x70#64 + 9#64 = x0 + 0x79#64 := by bv_omega
  rw [← h70_4, ← h70_8, ← h70_9]
  ipm have b6 consuming [hCnt, hPc, hMv, hPad] by
    (bupd_uninit_u32_u32_u8_pad7 (x0 + 0x70#64) sm.counter sm.previousCounter sm.messageVersion hpad.2)
  v5_ipm_do prog_steps_block
  have hslt : BitVec.slt speTagBaseWord 0#64 = true := by decide +kernel
  rw [hslt]; simp only [↓reduceIte]
  ipm have b0 consuming hTag by (bupd_uninit_u64 x0 speTagBaseWord)
  v5_ipm_apply hblk21

private theorem drop_ciphertext_prekey_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (x0 : BitVec 64) (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8))) (pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5 in
    (ctx ∗ CiphertextMessageOwn m.Block x0 .full (.preKey pm innerAddrs) ∗ m.Heap pa sa) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf 1 0
          GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_l2
          (FrameChunksAbLayout
            GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_hints.frameSize
            GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_hints.chunks))
        (Arm64ExtCallee.envCtxOf 1 (pl.atomAddr dropCiphertextAtom.id)
          [drop2DeallocCallee m pa sa hpl hrt hm])
        { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 [Val.int .w64 x0]
        (fun rets => matchGprList 0 rets fun _ => |==> (ptsToUninit x0 248 ∗ m.Heap pa sa)) := by
  open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5 in
  prog_inline
  intro ab _
  let bctx : MidBlockCtx arm64V4Arch .erased :=
    { prog := Arm64ExtCallee.progOf 1 0
        GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_l2
        (FrameChunksAbLayout
          GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_hints.frameSize
          GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_hints.chunks)
      ext := Arm64ExtCallee.envCtxOf 1 (pl.atomAddr dropCiphertextAtom.id)
        [drop2DeallocCallee m pa sa hpl hrt hm]
      cfg := { tlsBase := 0#64 }
      onExit := fun o _ => onExit o
      fn := GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_l2
      ab := ab
      post := fun rets => matchGprList 0 rets fun _ => |==> (ptsToUninit x0 248 ∗ m.Heap pa sa) }
  -- Block 19: drop pm.serialized -> Block 32 / Block 20
  have hblk19 :
      (ctx ∗ (|==> ptsToUninit x0 24) ∗ (|==> ptsToUninit (x0 + 0x18#64) 16) ∗
        (|==> ptsToUninit (x0 + 0x28#64) 16) ∗ (|==> ptsToUninit (x0 + 0x38#64) 32) ∗
        (|==> ptsToUninit (x0 + 0x58#64) 16) ∗ (|==> ptsToUninit (x0 + 0x68#64) 16) ∗
        (|==> ptsToUninit (x0 + 0x78#64) 8) ∗
        RustBoxSliceOwn m.Block (x0 + 0x80#64) .full pm.serialized ∗
        (|==> ptsToUninit (x0 + 0x90#64) 24) ∗ (|==> ptsToUninit (x0 + 0xa8#64) 32) ∗
        (|==> ptsToUninit (x0 + 0xc8#64) 32) ∗ (|==> ptsToUninit (x0 + 0xe8#64) 16) ∗
        m.Heap pa sa) ⊢ bctx.wpBlk 19 [Val.int .w64 x0] := by
    ipm enter as [hC, b0, b1, b2, b3, b4, b5, b6, hSer, b8, b9, b10, b11, hH]
    ipm have [exists sPtr, [pure hsP, hSPtr, hSLen, hSBuf]] consuming hSer by
      (rustBoxSliceOwn_unfold m.Block (x0 + 0x80#64) .full pm.serialized)
    have ha88 : x0 + 0x80#64 + 8#64 = x0 + 0x88#64 := by bv_omega
    rw [ha88]
    by_cases hs0 : pm.serialized.length = 0
    · simp only [hs0, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block; prog_enter; prog_steps_block)
      dsimp only [bctx, matchGprList]
      rw [← ha88]
      ipm have b7 consuming [hSPtr, hSLen] by (bupd_uninit_pair64 (x0 + 0x80#64) sPtr 0#64)
      ipm update uAll consuming [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] by
        (merge_prekey_bupd_uninit x0)
      ipm update intro
      ipm frame!
    · simp only [hs0, ↓reduceIte]
      ipm have [hSBytes, hSBlk] from hyp hSBuf
      have hne : (BitVec.ofNat 64 pm.serialized.length == 0#64) = false := by
        rw [ofNat64_beq_zero_iff hsP.2.1]; simp [hs0]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      ipm update [uSBytes, hSBlk'] consuming [hSBytes, hSBlk] by
        (bupd_uninit_box_for_dealloc m.Block sPtr pm.serialized (by omega))
      rw [← ha88]
      ipm have b7 consuming [hSPtr, hSLen] by
        (bupd_uninit_pair64 (x0 + 0x80#64) sPtr (BitVec.ofNat 64 pm.serialized.length))
      v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hsP.2.2.1⟩)
      dsimp only [bctx, matchGprList]
      ipm update uAll consuming [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] by
        (merge_prekey_bupd_uninit x0)
      ipm update intro
      ipm frame!
  -- Block 17: drop pm.message.serialized -> Block 19
  have hblk17 :
      (ctx ∗ (|==> ptsToUninit x0 24) ∗ (|==> ptsToUninit (x0 + 0x18#64) 16) ∗
        RustBoxSliceOwn m.Block (x0 + 0x28#64) .full pm.message.serialized ∗
        (|==> ptsToUninit (x0 + 0x38#64) 32) ∗ (|==> ptsToUninit (x0 + 0x58#64) 16) ∗
        (|==> ptsToUninit (x0 + 0x68#64) 16) ∗ (|==> ptsToUninit (x0 + 0x78#64) 8) ∗
        RustBoxSliceOwn m.Block (x0 + 0x80#64) .full pm.serialized ∗
        (|==> ptsToUninit (x0 + 0x90#64) 24) ∗ (|==> ptsToUninit (x0 + 0xa8#64) 32) ∗
        (|==> ptsToUninit (x0 + 0xc8#64) 32) ∗ (|==> ptsToUninit (x0 + 0xe8#64) 16) ∗
        m.Heap pa sa) ⊢ bctx.wpBlk 17 [Val.int .w64 x0] := by
    ipm enter as [hC, b0, b1, hSmSer, b3, b4, b5, b6, hSer, b8, b9, b10, b11, hH]
    ipm have [exists sPtr, [pure hsP, hSPtr, hSLen, hSBuf]] consuming hSmSer by
      (rustBoxSliceOwn_unfold m.Block (x0 + 0x28#64) .full pm.message.serialized)
    have ha30 : x0 + 0x28#64 + 8#64 = x0 + 0x30#64 := by bv_omega
    rw [ha30]
    by_cases hs0 : pm.message.serialized.length = 0
    · simp only [hs0, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [← ha30]
      ipm have b2 consuming [hSPtr, hSLen] by (bupd_uninit_pair64 (x0 + 0x28#64) sPtr 0#64)
      v5_ipm_apply hblk19
    · simp only [hs0, ↓reduceIte]
      ipm have [hSBytes, hSBlk] from hyp hSBuf
      have hne : (BitVec.ofNat 64 pm.message.serialized.length == 0#64) = false := by
        rw [ofNat64_beq_zero_iff hsP.2.1]; simp [hs0]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      ipm update [uSBytes, hSBlk'] consuming [hSBytes, hSBlk] by
        (bupd_uninit_box_for_dealloc m.Block sPtr pm.message.serialized (by omega))
      rw [← ha30]
      ipm have b2 consuming [hSPtr, hSLen] by
        (bupd_uninit_pair64 (x0 + 0x28#64) sPtr (BitVec.ofNat 64 pm.message.serialized.length))
      v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hsP.2.2.1⟩)
      v5_ipm_do prog_term
      v5_ipm_apply hblk19
  -- Block 14: drop innerAddrs -> Block 17
  have hblk14 :
      (ctx ∗ (|==> ptsToUninit x0 24) ∗ (|==> ptsToUninit (x0 + 0x18#64) 16) ∗
        RustBoxSliceOwn m.Block (x0 + 0x28#64) .full pm.message.serialized ∗
        (|==> ptsToUninit (x0 + 0x38#64) 32) ∗
        OptBoxSliceOwn m.Block (x0 + 0x58#64) .full innerAddrs ∗
        (|==> ptsToUninit (x0 + 0x68#64) 16) ∗ (|==> ptsToUninit (x0 + 0x78#64) 8) ∗
        RustBoxSliceOwn m.Block (x0 + 0x80#64) .full pm.serialized ∗
        (|==> ptsToUninit (x0 + 0x90#64) 24) ∗ (|==> ptsToUninit (x0 + 0xa8#64) 32) ∗
        (|==> ptsToUninit (x0 + 0xc8#64) 32) ∗ (|==> ptsToUninit (x0 + 0xe8#64) 16) ∗
        m.Heap pa sa) ⊢ bctx.wpBlk 14 [Val.int .w64 x0] := by
    cases innerAddrs with
    | none =>
      dsimp only [OptBoxSliceOwn]
      ipm enter as [hC, b0, b1, hSmSer, b3, hA, b5, b6, hSer, b8, b9, b10, b11, hH]
      ipm have [exists atail, [pure hat, hAPtr, hATail]] from hyp hA
      v5_ipm_do (prog_enter; prog_steps_block)
      ipm have b4 consuming [hAPtr, hATail] by (bupd_uninit_opt_box_none (x0 + 0x58#64) hat.2)
      v5_ipm_apply hblk17
    | some abs =>
      dsimp only [OptBoxSliceOwn]
      ipm enter as [hC, b0, b1, hSmSer, b3, hA, b5, b6, hSer, b8, b9, b10, b11, hH]
      ipm have [exists aPtr, [pure haP, hAPtr, hALen, hABuf]] consuming hA by
        (rustBoxSliceOwn_unfold m.Block (x0 + 0x58#64) .full abs)
      have ha60 : x0 + 0x58#64 + 8#64 = x0 + 0x60#64 := by bv_omega
      rw [ha60]
      have hanz : (aPtr == 0#64) = false := beq_false_of_ne haP.2.2.1
      by_cases ha0 : abs.length = 0
      · simp only [ha0, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [hanz]; simp only [Bool.false_eq_true, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [← ha60]
        ipm have b4 consuming [hAPtr, hALen] by (bupd_uninit_pair64 (x0 + 0x58#64) aPtr 0#64)
        v5_ipm_apply hblk17
      · simp only [ha0, ↓reduceIte]
        ipm have [hABytes, hABlk] from hyp hABuf
        have hne : (BitVec.ofNat 64 abs.length == 0#64) = false := by
          rw [ofNat64_beq_zero_iff haP.2.1]; simp [ha0]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [hanz]; simp only [Bool.false_eq_true, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        ipm update [uABytes, hABlk'] consuming [hABytes, hABlk] by
          (bupd_uninit_box_for_dealloc m.Block aPtr abs (by omega))
        rw [← ha60]
        ipm have b4 consuming [hAPtr, hALen] by
          (bupd_uninit_pair64 (x0 + 0x58#64) aPtr (BitVec.ofNat 64 abs.length))
        v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, haP.2.2.1⟩)
        v5_ipm_do prog_term
        v5_ipm_apply hblk17
  -- Block 12: drop pm.message.pqRatchet -> Block 14
  have hblk12 : ∀ (pqCap : Nat) (pqPtr : BitVec 64),
      pm.message.pqRatchet.length ≤ pqCap → pqCap < 2 ^ 63 → pqPtr ≠ 0#64 →
      (ctx ∗ ptsToU64 x0 .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (x0 + 8#64) .full pqPtr ∗
        ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 pm.message.pqRatchet.length) ∗
        (if pqCap = 0 then emp else ptsTo pqPtr .full pm.message.pqRatchet ∗
          ptsToUninit (pqPtr + BitVec.ofNat 64 pm.message.pqRatchet.length) (pqCap - pm.message.pqRatchet.length) ∗
          m.Block pqPtr pqCap) ∗
        (|==> ptsToUninit (x0 + 0x18#64) 16) ∗
        RustBoxSliceOwn m.Block (x0 + 0x28#64) .full pm.message.serialized ∗
        (|==> ptsToUninit (x0 + 0x38#64) 32) ∗
        OptBoxSliceOwn m.Block (x0 + 0x58#64) .full innerAddrs ∗
        (|==> ptsToUninit (x0 + 0x68#64) 16) ∗ (|==> ptsToUninit (x0 + 0x78#64) 8) ∗
        RustBoxSliceOwn m.Block (x0 + 0x80#64) .full pm.serialized ∗
        (|==> ptsToUninit (x0 + 0x90#64) 24) ∗ (|==> ptsToUninit (x0 + 0xa8#64) 32) ∗
        (|==> ptsToUninit (x0 + 0xc8#64) 32) ∗ (|==> ptsToUninit (x0 + 0xe8#64) 16) ∗
        m.Heap pa sa) ⊢
        bctx.wpBlk 12 [Val.int .w64 x0, Val.int .w64 (BitVec.ofNat 64 pqCap)] := by
    intro pqCap pqPtr hle h63 hnz
    by_cases hpq0 : pqCap = 0
    · simp only [hpq0, ↓reduceIte]
      ipm enter as [hC, hCap, hPtr, hLen, _, b1, hSmSer, b3, hA, b5, b6, hSer, b8, b9, b10, b11, hH]
      v5_ipm_do (prog_enter; prog_steps_block)
      ipm have b0 consuming [hCap, hPtr, hLen] by
        (bupd_uninit_triple64 x0 0#64 pqPtr (BitVec.ofNat 64 pm.message.pqRatchet.length))
      v5_ipm_apply hblk14
    · simp only [hpq0, ↓reduceIte]
      have hne : (BitVec.ofNat 64 pqCap == 0#64) = false := by
        rw [ofNat64_beq_zero_iff h63]; simp [hpq0]
      ipm enter as [hC, hCap, hPtr, hLen, hPqBuf, b1, hSmSer, b3, hA, b5, b6, hSer, b8, b9, b10, b11, hH]
      ipm have [hPqBytes, hPqRem, hPqBlk] from hyp hPqBuf
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      ipm update [uPqBuf, hPqBlk'] consuming [hPqBytes, hPqRem, hPqBlk] by
        (bupd_uninit_vec_for_dealloc m.Block pqPtr pm.message.pqRatchet pqCap hle (by omega))
      ipm have b0 consuming [hCap, hPtr, hLen] by
        (bupd_uninit_triple64 x0 (BitVec.ofNat 64 pqCap) pqPtr (BitVec.ofNat 64 pm.message.pqRatchet.length))
      v5_ipm_do (prog_ext_call! => _)
      v5_ipm_do prog_term
      v5_ipm_apply hblk14
  -- Block 10: drop pm.message.ciphertext -> Block 12
  have hblk10 : ∀ (pqCap : Nat) (pqPtr : BitVec 64),
      pm.message.pqRatchet.length ≤ pqCap → pqCap < 2 ^ 63 → pqPtr ≠ 0#64 →
      (ctx ∗ ptsToU64 x0 .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (x0 + 8#64) .full pqPtr ∗
        ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 pm.message.pqRatchet.length) ∗
        (if pqCap = 0 then emp else ptsTo pqPtr .full pm.message.pqRatchet ∗
          ptsToUninit (pqPtr + BitVec.ofNat 64 pm.message.pqRatchet.length) (pqCap - pm.message.pqRatchet.length) ∗
          m.Block pqPtr pqCap) ∗
        RustBoxSliceOwn m.Block (x0 + 0x18#64) .full pm.message.ciphertext ∗
        RustBoxSliceOwn m.Block (x0 + 0x28#64) .full pm.message.serialized ∗
        (|==> ptsToUninit (x0 + 0x38#64) 32) ∗
        OptBoxSliceOwn m.Block (x0 + 0x58#64) .full innerAddrs ∗
        (|==> ptsToUninit (x0 + 0x68#64) 16) ∗ (|==> ptsToUninit (x0 + 0x78#64) 8) ∗
        RustBoxSliceOwn m.Block (x0 + 0x80#64) .full pm.serialized ∗
        (|==> ptsToUninit (x0 + 0x90#64) 24) ∗ (|==> ptsToUninit (x0 + 0xa8#64) 32) ∗
        (|==> ptsToUninit (x0 + 0xc8#64) 32) ∗ (|==> ptsToUninit (x0 + 0xe8#64) 16) ∗
        m.Heap pa sa) ⊢
        bctx.wpBlk 10 [Val.int .w64 x0, Val.int .w64 (BitVec.ofNat 64 pqCap)] := by
    intro pqCap pqPtr hle h63 hnz
    ipm enter as [hC, hCap, hPtr, hLen, hBuf, hCt, hSmSer, b3, hA, b5, b6, hSer, b8, b9, b10, b11, hH]
    ipm have [exists ctPtr, [pure hctP, hCtPtr, hCtLen, hCtBuf]] consuming hCt by
      (rustBoxSliceOwn_unfold m.Block (x0 + 0x18#64) .full pm.message.ciphertext)
    have ha20 : x0 + 0x18#64 + 8#64 = x0 + 0x20#64 := by bv_omega
    rw [ha20]
    by_cases hct0 : pm.message.ciphertext.length = 0
    · simp only [hct0, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [← ha20]
      ipm have b1 consuming [hCtPtr, hCtLen] by (bupd_uninit_pair64 (x0 + 0x18#64) ctPtr 0#64)
      v5_ipm_apply (hblk12 pqCap pqPtr hle h63 hnz)
    · simp only [hct0, ↓reduceIte]
      ipm have [hCtBytes, hCtBlk] from hyp hCtBuf
      have hne : (BitVec.ofNat 64 pm.message.ciphertext.length == 0#64) = false := by
        rw [ofNat64_beq_zero_iff hctP.2.1]; simp [hct0]
      v5_ipm_do (prog_enter; prog_steps_block)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block)
      ipm update [uCtBytes, hCtBlk'] consuming [hCtBytes, hCtBlk] by
        (bupd_uninit_box_for_dealloc m.Block ctPtr pm.message.ciphertext (by omega))
      rw [← ha20]
      ipm have b1 consuming [hCtPtr, hCtLen] by
        (bupd_uninit_pair64 (x0 + 0x18#64) ctPtr (BitVec.ofNat 64 pm.message.ciphertext.length))
      v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hctP.2.2.1⟩)
      v5_ipm_do prog_term
      v5_ipm_apply (hblk12 pqCap pqPtr hle h63 hnz)
  -- Block 7: drop pm.kyberPayload -> Block 10
  have hblk7 : ∀ (pqCap : Nat) (pqPtr : BitVec 64),
      pm.message.pqRatchet.length ≤ pqCap → pqCap < 2 ^ 63 → pqPtr ≠ 0#64 →
      (ctx ∗ ptsToU64 x0 .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (x0 + 8#64) .full pqPtr ∗
        ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 pm.message.pqRatchet.length) ∗
        (if pqCap = 0 then emp else ptsTo pqPtr .full pm.message.pqRatchet ∗
          ptsToUninit (pqPtr + BitVec.ofNat 64 pm.message.pqRatchet.length) (pqCap - pm.message.pqRatchet.length) ∗
          m.Block pqPtr pqCap) ∗
        RustBoxSliceOwn m.Block (x0 + 0x18#64) .full pm.message.ciphertext ∗
        RustBoxSliceOwn m.Block (x0 + 0x28#64) .full pm.message.serialized ∗
        (|==> ptsToUninit (x0 + 0x38#64) 32) ∗
        OptBoxSliceOwn m.Block (x0 + 0x58#64) .full innerAddrs ∗
        (|==> ptsToUninit (x0 + 0x68#64) 16) ∗ (|==> ptsToUninit (x0 + 0x78#64) 8) ∗
        RustBoxSliceOwn m.Block (x0 + 0x80#64) .full pm.serialized ∗
        OptKyberPayloadOwn m.Block (x0 + 0x90#64) .full pm.kyberPayload ∗
        (|==> ptsToUninit (x0 + 0xa8#64) 32) ∗ (|==> ptsToUninit (x0 + 0xc8#64) 32) ∗
        (|==> ptsToUninit (x0 + 0xe8#64) 16) ∗ m.Heap pa sa) ⊢
        bctx.wpBlk 7 [Val.int .w64 x0, Val.int .w64 (BitVec.ofNat 64 pqCap)] := by
    intro pqCap pqPtr hle h63 hnz
    cases hkp : pm.kyberPayload with
    | none =>
      dsimp only [OptKyberPayloadOwn]
      ipm enter as [hC, hCap, hPtr, hLen, hBuf, hCt, hSmSer, b3, hA, b5, b6, hSer, hK, b9, b10, b11, hH]
      ipm have [exists ktail, [pure hkt, hKPtr, hKTail]] from hyp hK
      v5_ipm_do (prog_enter; prog_steps_block)
      ipm have b8 consuming [hKPtr, hKTail] by (bupd_uninit_opt_kyber_none (x0 + 0x90#64) hkt.2)
      v5_ipm_apply (hblk10 pqCap pqPtr hle h63 hnz)
    | some kp =>
      dsimp only [OptKyberPayloadOwn]
      ipm enter as [hC, hCap, hPtr, hLen, hBuf, hCt, hSmSer, b3, hA, b5, b6, hSer, hK, b9, b10, b11, hH]
      ipm have [exists kpad4, [pure hkp4, hKBox, hKId, hKPad]] from hyp hK
      ipm have [exists kPtr, [pure hkP, hKPtr, hKLen, hKBuf]] consuming hKBox by
        (rustBoxSliceOwn_unfold m.Block (x0 + 0x90#64) .full kp.ciphertext)
      have ha98 : x0 + 0x90#64 + 8#64 = x0 + 0x98#64 := by bv_omega
      have haa0 : x0 + 0x90#64 + 16#64 = x0 + 0xa0#64 := by bv_omega
      have haa4 : x0 + 0x90#64 + 20#64 = x0 + 0xa4#64 := by bv_omega
      rw [ha98, haa0, haa4]
      have hknz : (kPtr == 0#64) = false := beq_false_of_ne hkP.2.2.1
      by_cases hk0 : kp.ciphertext.length = 0
      · simp only [hk0, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [hknz]; simp only [Bool.false_eq_true, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [← ha98, ← haa0, ← haa4]
        ipm have b8 consuming [hKPtr, hKLen, hKId, hKPad] by
          (bupd_uninit_opt_kyber_some (x0 + 0x90#64) kPtr 0#64 kp.preKeyId hkp4.2)
        v5_ipm_apply (hblk10 pqCap pqPtr hle h63 hnz)
      · simp only [hk0, ↓reduceIte]
        ipm have [hKBytes, hKBlk] from hyp hKBuf
        have hne : (BitVec.ofNat 64 kp.ciphertext.length == 0#64) = false := by
          rw [ofNat64_beq_zero_iff hkP.2.1]; simp [hk0]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [hknz]; simp only [Bool.false_eq_true, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        ipm update [uKBytes, hKBlk'] consuming [hKBytes, hKBlk] by
          (bupd_uninit_box_for_dealloc m.Block kPtr kp.ciphertext (by omega))
        rw [← ha98, ← haa0, ← haa4]
        ipm have b8 consuming [hKPtr, hKLen, hKId, hKPad] by
          (bupd_uninit_opt_kyber_some (x0 + 0x90#64) kPtr (BitVec.ofNat 64 kp.ciphertext.length) kp.preKeyId hkp4.2)
        v5_ipm_do (prog_ext_call! => _; · exact ⟨rfl, hkP.2.2.1⟩)
        v5_ipm_do prog_term
        v5_ipm_apply (hblk10 pqCap pqPtr hle h63 hnz)
  -- Entry Block 0 -> Block 1 -> Block 7
  dsimp only [CiphertextMessageOwn, PreKeySignalMessageOwn, SignalMessageOwn, RustVecU8Own]
  ipm enter as [hC, hCm, hH]
  ipm have [exists padPm, [pure hpm, hSm, hOpk, hPmSer, hKyb, hBk, hIk, hReg, hSpk, hMvPm, hPadPm]] from hyp hCm
  ipm have [exists padSm, [pure hsm, hPq, hCt, hSmSer, hRk, hAddrs, hCnt, hPc, hMvSm, hPadSm]] from hyp hSm
  ipm have [exists pqCap, [exists pqPtr, [pure hpqP, hPqCap, hPqPtr, hPqLen, hPqBuf]]] from hyp hPq
  ipm have b3 consuming hRk by (bupd_uninit_pk (x0 + 0x38#64) pm.message.senderRatchetKey)
  have h68_4 : x0 + 0x68#64 + 4#64 = x0 + 0x6c#64 := by bv_omega
  have h68_8 : x0 + 0x68#64 + 8#64 = x0 + 0x70#64 := by bv_omega
  have h68_9 : x0 + 0x68#64 + 9#64 = x0 + 0x71#64 := by bv_omega
  rw [← h68_4, ← h68_8, ← h68_9]
  ipm have b5 consuming [hCnt, hPc, hMvSm, hPadSm] by
    (bupd_uninit_u32_u32_u8_pad7 (x0 + 0x68#64) pm.message.counter pm.message.previousCounter pm.message.messageVersion hsm.2)
  ipm have b6 consuming hOpk by (bupd_uninit_opt_pre_key_id (x0 + 0x78#64) pm.preKeyId)
  ipm have b9 consuming hBk by (bupd_uninit_pk (x0 + 0xa8#64) pm.baseKey)
  ipm have b10 consuming hIk by (bupd_uninit_ik (x0 + 0xc8#64) pm.identityKey)
  have he8_4 : x0 + 0xe8#64 + 4#64 = x0 + 0xec#64 := by bv_omega
  have he8_8 : x0 + 0xe8#64 + 8#64 = x0 + 0xf0#64 := by bv_omega
  have he8_9 : x0 + 0xe8#64 + 9#64 = x0 + 0xf1#64 := by bv_omega
  rw [← he8_4, ← he8_8, ← he8_9]
  ipm have b11 consuming [hReg, hSpk, hMvPm, hPadPm] by
    (bupd_uninit_u32_u32_u8_pad7 (x0 + 0xe8#64) pm.registrationId pm.signedPreKeyId pm.messageVersion hpm.2)
  v5_ipm_do prog_steps_block
  rw [slt_zero_of_lt_pow63 hpqP.2.2.1]
  have h10 : (1#64 == 0#64) = false := by decide +kernel
  simp only [↓reduceIte, Bool.false_eq_true, h10]
  v5_ipm_do (prog_enter; prog_steps_block)
  v5_ipm_apply (hblk7 pqCap pqPtr hpqP.2.1 hpqP.2.2.1 hpqP.2.2.2.1)

public section

theorem drop_glue_ciphertext_rd_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (cm : CiphertextMessageVal) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliRatchetDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr dropCiphertextAtom.id) ctx
      (dropGlueCiphertextSpec m.Heap m.Block selfPtr cm physAvail slotsAvail m.freeStackNeed) := by
  open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5 in
  refine abiCallOk_bupd_post ?_
  have hcode : ctx ⊢ CodeAtomLoaded dropCiphertextAtom pl := rd_ctx_drop_ciphertext_code hctx
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded dropCiphertextAtom pl :=
    Entails.trans (Entails.of_eq (AtomSep.sepConj_emp ctx).symm)
      (Entails.trans (AtomSep.sepConj_elim_right ctx emp)
        (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers dropCiphertextAtom.id)))
  let callees := [drop2DeallocCallee m physAvail slotsAvail hpl hrt hm]
  refine abiCallOk_of_midFn_ext (onExit := onExit) (ctx := ctx)
    (ccTable := GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_ccTable)
    (flavor := .sysv) (entryAddr := pl.atomAddr dropCiphertextAtom.id)
    1 0 1 0 GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_l2 callees
    (32 + m.freeStackNeed)
    (fun xs => match xs with
      | [x0] => ⌜x0 = selfPtr⌝ ∗ CiphertextMessageOwn m.Block selfPtr .full cm ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ => |==> (ptsToUninit selfPtr 248 ∗ m.Heap physAvail slotsAvail))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_lowerSoundWith
        onExit pl ctx envCtx m.freeStackNeed
        (fun d => Arm64ExtCallee.stackOf 1 (32 + m.freeStackNeed) callees d.sym)
        hcode hven
        (by
          intro d hd
          simp only [GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_hints,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          simp [callees, drop2DeallocCallee, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [GeneratedLean.VDec.CliV5RatchetDrop2Decomp.cliRatchetDrop2_hints,
            List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          simp [callees, drop2DeallocCallee, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
            rustDeallocSym, AtomSep.ObjLink.LinkPlacement.isUndefWeakTarget])))
    (fun xs hlen => by
      match xs with
      | [x0] =>
        ipm enter as [hCtx, pure hx0, hCm, hHeap]
        subst hx0
        ipm exit
        cases cm with
        | signal sm addrs =>
          exact Entails.trans (by ipm enter; ipm frame!)
            (drop_ciphertext_signal_wp m x0 sm addrs physAvail slotsAvail hpl hrt hm)
        | preKey pm innerAddrs =>
          exact Entails.trans (by ipm enter; ipm frame!)
            (drop_ciphertext_prekey_wp m x0 pm innerAddrs physAvail slotsAvail hpl hrt hm))
    (hEntryCc := by decide +kernel)
    (hStack := by exact Nat.le_refl _)
    (hNodup := by simp [callees, drop2DeallocCallee, Arm64ExtCallee.ofAbiCallOk])
    (hSelfNotIn := by simp [callees, drop2DeallocCallee, Arm64ExtCallee.ofAbiCallOk])

theorem drop_glue_ciphertext_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfPtr : BitVec 64) (cm : CiphertextMessageVal) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr dropCiphertextAtom.id) ctx
      (dropGlueCiphertextSpec m.Heap m.Block selfPtr cm physAvail slotsAvail m.freeStackNeed) :=
  drop_glue_ciphertext_rd_ok m selfPtr cm physAvail slotsAvail hpl
    (cliHrmLoadedCtx_to_ratchetDecrypt hctx) hrt hm

end

end LibsignalBinary.Proofs.Cli.RatchetDrop2
