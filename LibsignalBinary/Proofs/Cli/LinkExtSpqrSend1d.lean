/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ChunkedSend
import LibsignalBinary.Proofs.Cli.SpqrSendOwn
import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1b

/-!
# `Ct1Sampled::send_ct1_chunk` (`Tag64`) & `cliSpqrSendArmsExtraDeps_holds` (`Cli.LinkExtSpqrSend1d`)

Part of [LibsignalBinary](../../../README.md).

Discharges the 64-bit discriminant contract `cli_spqr_ct1_sampled_send_ct1_chunk_tag64_ok` via
`Spqr.ChunkedSend.ct1Sampled_send_ct1_chunk_sym_gen_ok` and assembles `cliSpqrSendArmsExtraDeps_holds`
(`CliSpqrSendArmsExtraDeps`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1d

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent GName Entails ptsToU8)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (PolyEncoder PolyDecoder Chunk)
open CryptoVerification.SpqrV1Sync.SendTotal (EncWF)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliFullPlacement)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Spqr.Defs (spqrCt1SampledSendCt1ChunkSym)
open LibsignalBinary.Proofs.Spqr.ChunkedSend (polyEncoderNextChunkPtrSpecOf sendChunkBraidSpecOf
  ct1Sampled_send_ct1_chunk_sym_gen_ok)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2OnExit cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (PolyEncoderTag64Own)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (Relocatable)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (NextChunkExtraPre NextChunkExtraPost)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (relocatable_polyEncoderTag64Own
  polyEncoderNextChunkTag64PtrSpec sendChunkBraidTag64Spec CliSpqrSendArmsExtraDeps)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded CliNonProtocolNoMlKemLoaded
  cliStartupPlacement_of_full nonProtocol_to_noMlKem noMlKem_to_sckaInfo noMlKem_to_spqrFull
  cli_memcpy_uninit_of_nonProtocolNoMlKem)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1b (polyDecoderOwn_eq
  cli_spqr_poly_encode_bytes_tag64_of_nonProtocolNoMlKem)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1a (CliMlkemPkSlicePlacement CliMlkemPkSliceCtx
  cli_mlkem_pk1_ok cli_mlkem_pk2_ok
  cli_spqr_poly_next_chunk_tag64_tight_of_nonProtocolNoMlKem
  cli_spqr_poly_next_chunk_tag64_of_nonProtocolNoMlKem
  cli_spqr_keys_sampled_send_hdr_chunk_68_of_nonProtocolNoMlKem)

/-- `onExit`-polymorphic `Ct1Sampled::send_ct1_chunk` (`Tag64`) over `CliNonProtocolNoMlKemLoaded`. -/
theorem cli_spqr_ct1_sampled_send_ct1_chunk_tag64_of_nonProtocolNoMlKem
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx)
    (UcOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
    (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk) (pa sa : Nat)
    (hUc : Relocatable 0x80 UcOwn)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrCt1SampledSendCt1ChunkSym) ctx
      (sendChunkBraidTag64Spec m.Block 0x80 64 UcOwn selfPtr sretPtr enc enc' dec chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa)
        cliSpqrSendBudgets.nextChunkStack) :=
  AbiCallOk.conseq
    (spec := sendChunkBraidSpecOf _ (fun p e => PolyEncoderTag64Own _ p .full e)
      0x80 0x560 UcOwn selfPtr sretPtr enc enc' dec chunk _ _ 13472)
    (by dsimp only [sendChunkBraidSpecOf, sendChunkBraidTag64Spec, cliSpqrSendBudgets]; decide)
    (fun _ => by
      dsimp only [sendChunkBraidSpecOf, sendChunkBraidTag64Spec]
      rw [polyDecoderOwn_eq]; exact Entails.rfl)
    (fun _ _ => by
      dsimp only [sendChunkBraidSpecOf, sendChunkBraidTag64Spec]
      rw [polyDecoderOwn_eq]; exact Entails.rfl)
    (ct1Sampled_send_ct1_chunk_sym_gen_ok _ (fun p e => PolyEncoderTag64Own _ p .full e)
      UcOwn selfPtr sretPtr enc enc' dec chunk _ _ 13472
      hfull.spqrFull.chunkedSend
      (Entails.trans (noMlKem_to_spqrFull hstat) (by extract_loaded_ctx))
      (fun e => relocatable_polyEncoderTag64Own _ e) hUc (cli_memcpy_uninit_of_nonProtocolNoMlKem hfull hstat .full)
      (fun eP cP h1 h2 _ h4 _ =>
        AbiCallOk.conseq
          (spec := polyEncoderNextChunkTag64PtrSpec _ eP cP enc enc' chunk _ _ 13472)
          (Nat.le_refl _)
          (fun _ => by
            dsimp only [polyEncoderNextChunkPtrSpecOf, polyEncoderNextChunkTag64PtrSpec]
            exact AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx8⟩ =>
              AtomSep.pure_sepConj_intro_left ⟨hx0, hx8, h2, h1, h4⟩ Entails.rfl)
          (fun _ _ => Entails.rfl)
          (cli_spqr_poly_next_chunk_tag64_tight_of_nonProtocolNoMlKem hfull hrt i sp0 γ lseFlag
            hstat hlse hm eP cP enc enc' chunk pa sa hwf hnc)))

/-- `Ct1Sampled::send_ct1_chunk` (`Tag64`, `0x80` B `UcOwn`) matching `CliSpqrSendArmsExtraDeps`. -/
theorem cli_spqr_ct1_sampled_send_ct1_chunk_tag64_ok {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx)
    (UcOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
    (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk) (pa sa : Nat)
    (hUc : Relocatable 0x80 UcOwn)
    (hwf : ∃ len, len ≤ 1152 ∧ EncWF len enc) (hnc : PolyEncoder.nextChunk enc = .ok (enc', chunk)) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    AbiCallOk onExit (pl.symAddr spqrCt1SampledSendCt1ChunkSym) ctx
      (sendChunkBraidTag64Spec m.Block 0x80 64 UcOwn selfPtr sretPtr enc enc' dec chunk
        (NextChunkExtraPre pl m.Heap cliSpqrSendBudgets pa sa)
        (NextChunkExtraPost pl m.Heap cliSpqrSendBudgets pa sa)
        cliSpqrSendBudgets.nextChunkStack) :=
  cli_spqr_ct1_sampled_send_ct1_chunk_tag64_of_nonProtocolNoMlKem hfull hrt i sp0 γ lseFlag
    (nonProtocol_to_noMlKem hstat) hlse hm UcOwn selfPtr sretPtr enc enc' dec chunk pa sa hUc hwf hnc

/-- `onExit`-polymorphic `CliSpqrSendArmsExtraDeps` constructor over `CliNonProtocolNoMlKemLoaded`
(with `allowMlKem`-guarded `pk1`/`pk2`). -/
theorem cliSpqrSendArmsExtraDeps_of_nonProtocolNoMlKem {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hplPk : CliMlkemPkSlicePlacement pl)
    (i : Inputs) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
    {ctx : SepProp} [SepPersistent ctx] {allowMlKem : Prop}
    (hstat : ctx ⊢ CliNonProtocolNoMlKemLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hctxPk : allowMlKem → ctx ⊢ CliMlkemPkSliceCtx pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ).Ctx) :
    let m := cliMkMallocngGib2OnExit onExit (cliStartupPlacement_of_full hfull) sp0 i phdrAddr phnum γ
    CliSpqrSendArmsExtraDeps onExit pl ctx m cliSpqrSendBudgets allowMlKem where
  ctx_scka_info := noMlKem_to_sckaInfo hstat
  mlkem_pk1_ok := fun hmk => cli_mlkem_pk1_ok hplPk (hctxPk hmk)
  mlkem_pk2_ok := fun hmk => cli_mlkem_pk2_ok hplPk (hctxPk hmk)
  keys_sampled_send_hdr_chunk_68_ok :=
    cli_spqr_keys_sampled_send_hdr_chunk_68_of_nonProtocolNoMlKem hfull hrt i sp0 γ lseFlag hstat hlse hm
  ct1_sampled_send_ct1_chunk_tag64_ok :=
    cli_spqr_ct1_sampled_send_ct1_chunk_tag64_of_nonProtocolNoMlKem hfull hrt i sp0 γ lseFlag hstat hlse hm
  poly_encode_bytes_tag64_ok :=
    cli_spqr_poly_encode_bytes_tag64_of_nonProtocolNoMlKem hfull hrt i sp0 γ hstat hm
  poly_next_chunk_tag64_ok :=
    cli_spqr_poly_next_chunk_tag64_of_nonProtocolNoMlKem hfull hrt i sp0 γ lseFlag hstat hlse hm

/-- Full `0-sorry` discharge of `CliSpqrSendArmsExtraDeps` on `cliMkMallocngGib2`. -/
theorem cliSpqrSendArmsExtraDeps_holds {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr) (hrt : RuntimeSatisfiesModule pl)
    (hplPk : CliMlkemPkSlicePlacement pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
    {ctx : SepProp} [SepPersistent ctx]
    (hstat : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hctxPk : ctx ⊢ CliMlkemPkSliceCtx pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
    CliSpqrSendArmsExtraDeps onExit pl ctx m cliSpqrSendBudgets :=
  cliSpqrSendArmsExtraDeps_of_nonProtocolNoMlKem hfull hrt hplPk i sp0 γ lseFlag
    (nonProtocol_to_noMlKem hstat) (fun _ => hctxPk) hlse hm

end LibsignalBinary.Proofs.Cli.LinkExtSpqrSend1d
