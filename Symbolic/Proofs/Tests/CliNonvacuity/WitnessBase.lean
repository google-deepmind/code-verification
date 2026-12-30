/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Refinement.Cli.ExternWitness -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.Refinement.Cli.RecvWhisperNonVacuityBase
public import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Sem -- shake: keep
import Symbolic.Proofs.Tests.CliNonvacuity.Defs -- shake: keep
import Symbolic.Tests.Nonvacuity.SetupTrace -- shake: keep

/-!
# Collision-Free Witness Primitives, `CliHooks`, and `ExternInterpretation`

Defines the keyed involutive `xorBlock` AES-256-CBC cipher, collision-free SHA-256 mixer and
Kyber-1024 witness primitives, concrete `myBaseInterp`, `myHooks`, `myParams`, and `myInterp`
witnesses, and `myInterp_total : ExternInterpretationTotalOnUsedSymbols myInterp`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase

open ByteSpecs (Block cbcEncrypt cbcDecRaw pkcs7Blocks blockToBytesLE)
open CryptoGames.CBC (AesKey)
open CryptoGames.HMAC (toBEBytes hmacWith sha256With)
open CryptoProofLib.Refinement (ByteString ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement
  (sha256CompressFunction sha256CompressSymbol aesCbcEncryptSymbol aesCbcDecryptSymbol)
open DY.Libsignal.PQXDH.Refinement
  (kyberEncapsSymbol kyberDecapsSymbol mlkem768FromSeedSymbol mlkem768ValidatePkSymbol
   mlkem768Encaps1Symbol mlkem768Encaps2Symbol mlkem768DecapsSymbol)
open DY.Libsignal.Composed.Refinement (ExternInterpretationTotalOnUsedSymbols)
open CryptoVerification.E2E (PEParams)
open CryptoVerification.SignalSession (CliHooks)
open Symbolic.Proofs.Tests.Refinement.Cli
  (cliWitnessInterp cliWitnessInterp_total cliWitnessHooks)
open Symbolic.Proofs.Tests.Refinement.Cli.NonVacuityHelpers (nvMlKem)
open Symbolic.Swarm.CREF.Cli (interpOfParams interpOfParams_other hmacFnOf_interpOfParams)
open Symbolic.Swarm.TRREF.SpqrSemOf (bytesToVec)

/-! ## Keyed Involutive AES-256-CBC (`xorBlock`) -/

@[expose] def xorKeyMask (k : AesKey) : Block :=
  k.extractLsb' 0 128 ^^^ k.extractLsb' 128 128

@[expose] def xorBlock (k : AesKey) (b : Block) : Block := b ^^^ xorKeyMask k

theorem xorBlock_involutive (k : AesKey) (b : Block) : xorBlock k (xorBlock k b) = b := by
  unfold xorBlock; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem aesCbcEncrypt_eq_byteSpecs (E : AesKey → Block → Block) (k : AesKey) (iv : Block)
    (p : HwBytes) :
    CryptoGames.LibsignalSession.aesCbcEncrypt E k iv p =
      (cbcEncrypt (E k) iv (pkcs7Blocks (⟨p, rfl⟩ : ByteSpecs.Plain p.length))).toList.flatMap
        blockToBytesLE :=
  Symbolic.Proofs.Tests.Refinement.Cli.aesCbcEncrypt_eq_byteSpecs E k iv p

theorem aesCbcDecrypt_eq_byteSpecs (D : AesKey → Block → Block) (k : AesKey) (iv : Block)
    (c : HwBytes) :
    CryptoGames.LibsignalSession.aesCbcDecrypt D k iv c = cbcDecRaw D k iv c :=
  Symbolic.Proofs.Tests.Refinement.Cli.aesCbcDecrypt_eq_byteSpecs D k iv c

theorem aesCbcEncrypt_of_decrypt_xor (c p : HwBytes) (k : AesKey) (iv : Block)
    (hdec : CryptoGames.LibsignalSession.aesCbcDecrypt xorBlock k iv c = some p) :
    CryptoGames.LibsignalSession.aesCbcEncrypt xorBlock k iv p = c :=
  Symbolic.Proofs.Tests.Refinement.Cli.aesCbcEncrypt_of_decrypt_involutive xorBlock
    xorBlock_involutive c p k iv hdec

theorem le_length_aesCbcEncrypt (E : AesKey → Block → Block) (k : AesKey) (iv : Block)
    (p : HwBytes) :
    16 ≤ (CryptoGames.LibsignalSession.aesCbcEncrypt E k iv p).length :=
  Symbolic.Proofs.Tests.Refinement.Cli.le_length_aesCbcEncrypt E k iv p

/-! ## Collision-Free SHA-256 Mixer and Kyber-1024 Primitives -/

@[expose] def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  @Nat.casesOn (fun _ => α) n (k 0) (fun m => k (Nat.add m 1))

private theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

@[expose] def shaMixStepN {α : Type} (w0 w1 w2 w3 w4 w5 w6 w7 v : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) : α :=
  let rot := Nat.lor (Nat.land (Nat.shiftLeft w0 7) 4294967295) (Nat.shiftRight w0 25)
  forceNat (Nat.mod (Nat.add (Nat.add (Nat.add rot w4) v) 0x9e3779b9) 4294967296) fun t =>
  forceNat (Nat.xor w1 v) fun w0' =>
  forceNat (Nat.mod (Nat.add w2 t) 4294967296) fun w1' =>
  forceNat (Nat.xor w4 (Nat.land (Nat.shiftLeft t 3) 4294967295)) fun w3' =>
  forceNat (Nat.mod (Nat.add w5 w0) 4294967296) fun w4' =>
  forceNat (Nat.xor w7 (Nat.shiftRight t 5)) fun w6' =>
  k w0' w1' w3 w3' w4' w6 w6' t

@[expose] def shaMixLoopN {α : Type} :
    List (BitVec 8) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    (Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) → α
  | [], w0, w1, w2, w3, w4, w5, w6, w7, k => k w0 w1 w2 w3 w4 w5 w6 w7
  | b :: bs, w0, w1, w2, w3, w4, w5, w6, w7, k =>
    forceNat b.toNat fun v =>
      shaMixStepN w0 w1 w2 w3 w4 w5 w6 w7 v fun w0' w1' w2' w3' w4' w5' w6' w7' =>
        shaMixLoopN bs w0' w1' w2' w3' w4' w5' w6' w7' k

@[expose] def word32LENat (w : Nat) : HwBytes :=
  [BitVec.ofNat 8 (Nat.mod w 256),
   BitVec.ofNat 8 (Nat.mod (Nat.div w 256) 256),
   BitVec.ofNat 8 (Nat.mod (Nat.div w 65536) 256),
   BitVec.ofNat 8 (Nat.div w 16777216)]

@[expose] def mySha256Raw (st blk : ByteString) : HwBytes :=
  shaMixLoopN st
    0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
    0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19
    fun w0 w1 w2 w3 w4 w5 w6 w7 =>
  shaMixStepN w0 w1 w2 w3 w4 w5 w6 w7 0xA5
    fun w0 w1 w2 w3 w4 w5 w6 w7 =>
  shaMixLoopN blk w0 w1 w2 w3 w4 w5 w6 w7
    fun w0 w1 w2 w3 w4 w5 w6 w7 =>
  word32LENat w0 ++ word32LENat w1 ++ word32LENat w2 ++ word32LENat w3 ++
    word32LENat w4 ++ word32LENat w5 ++ word32LENat w6 ++ word32LENat w7

private theorem shaMixLoopN_length {n : Nat}
    {k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → HwBytes}
    (hk : ∀ a b c d e f g h, (k a b c d e f g h).length = n) :
    ∀ (bs : List (BitVec 8)) (w0 w1 w2 w3 w4 w5 w6 w7 : Nat),
      (shaMixLoopN bs w0 w1 w2 w3 w4 w5 w6 w7 k).length = n
  | [], w0, w1, w2, w3, w4, w5, w6, w7 => hk w0 w1 w2 w3 w4 w5 w6 w7
  | _ :: bs, w0, w1, w2, w3, w4, w5, w6, w7 => by
    unfold shaMixLoopN shaMixStepN
    simp only [forceNat_eq]
    exact shaMixLoopN_length hk bs _ _ _ _ _ _ _ _

@[simp] theorem length_mySha256Raw (st blk : ByteString) : (mySha256Raw st blk).length = 32 := by
  unfold mySha256Raw
  apply shaMixLoopN_length
  intro _ _ _ _ _ _ _ _
  unfold shaMixStepN
  simp only [forceNat_eq]
  apply shaMixLoopN_length
  intro _ _ _ _ _ _ _ _
  rfl

@[expose] def myKyberCt (pk rand : ByteString) : HwBytes :=
  [0xA1#8] ++ (rand ++ List.replicate 32 0#8).take 32 ++
    (pk ++ List.replicate 32 0#8).take 32 ++ List.replicate 1503 0#8

@[expose] def myKyberSsFromRand (pk rand : ByteString) : HwBytes :=
  List.zipWith (fun r p => r ^^^ p ^^^ 0xA2#8) ((rand ++ List.replicate 32 0#8).take 32)
    ((pk ++ List.replicate 32 0#8).take 32)

@[expose] def myKyberDecapRaw (sk ct : ByteString) : HwBytes :=
  List.zipWith (fun r p => r ^^^ p ^^^ 0xA2#8) ((ct.drop 1 ++ List.replicate 32 0#8).take 32)
    ((sk.drop 1536 ++ List.replicate 32 0#8).take 32)

@[simp] theorem length_myKyberCt (pk rand : ByteString) : (myKyberCt pk rand).length = 1568 := by
  simp only [myKyberCt, List.length_append, List.length_cons, List.length_nil,
    List.length_take, List.length_replicate]; omega

@[simp] theorem length_myKyberSsFromRand (pk rand : ByteString) :
    (myKyberSsFromRand pk rand).length = 32 := by
  simp only [myKyberSsFromRand, List.length_zipWith, List.length_take, List.length_append,
    List.length_replicate]; omega

@[simp] theorem length_myKyberDecapRaw (sk ct : ByteString) :
    (myKyberDecapRaw sk ct).length = 32 := by
  simp only [myKyberDecapRaw, List.length_zipWith, List.length_take, List.length_append,
    List.length_replicate]; omega

/-! ## Witness Interpretation, Hooks, Totality, Contracts, and Agreement -/

@[expose] def myBaseInterp : ExternInterpretation := fun sym args =>
  if sym == sha256CompressSymbol then
    match args with | [st, blk] => some (mySha256Raw st blk) | _ => some (List.replicate 32 0#8)
  else if sym == aesCbcEncryptSymbol then
    match args with
    | [p, k, iv] => some (CryptoGames.LibsignalSession.aesCbcEncrypt xorBlock
        (CryptoGames.HKDF.bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) p)
    | _ => some (List.replicate 16 0#8)
  else if sym == aesCbcDecryptSymbol then
    match args with
    | [c, k, iv] => CryptoGames.LibsignalSession.aesCbcDecrypt xorBlock
        (CryptoGames.HKDF.bytesToKey32 k) (CryptoGames.CBC.bytesToBlock iv) c
    | _ => none
  else if sym == kyberEncapsSymbol then
    match args with
    | [pk, rand] => some (myKyberCt pk rand ++ myKyberSsFromRand pk rand)
    | _ => some (List.replicate 1600 0#8)
  else if sym == kyberDecapsSymbol then
    match args with
    | [sk, ct] => some (myKyberDecapRaw sk ct)
    | _ => some (List.replicate 32 0#8)
  else cliWitnessInterp sym args

@[expose] def myHooks : CliHooks :=
  { cliWitnessHooks with
    C := { cliWitnessHooks.C with F := sha256CompressFunction myBaseInterp, E := xorBlock, D := xorBlock }
    Q :=
      { F512 := fun _ _ => List.Vector.replicate 8 0#64
        encaps := fun pk rand =>
          (⟨myKyberCt pk.toList rand.toList, length_myKyberCt pk.toList rand.toList⟩,
           ⟨myKyberSsFromRand pk.toList rand.toList, length_myKyberSsFromRand pk.toList rand.toList⟩)
        decaps := fun sk ct =>
          ⟨myKyberDecapRaw sk.toList ct.toList, length_myKyberDecapRaw sk.toList ct.toList⟩
        K := nvMlKem } }

@[expose] def myParams : PEParams := ⟨myHooks.C, myHooks.Q⟩
@[expose] def myInterp : ExternInterpretation := interpOfParams myBaseInterp myParams

@[expose] def isOverriddenBase (sym : String) : Bool :=
  sym == sha256CompressSymbol || sym == aesCbcEncryptSymbol || sym == aesCbcDecryptSymbol ||
    sym == kyberEncapsSymbol || sym == kyberDecapsSymbol

theorem myBaseInterp_other {sym : String} (h : isOverriddenBase sym = false) :
    myBaseInterp sym = cliWitnessInterp sym := by
  unfold isOverriddenBase at h; simp only [Bool.or_eq_false_iff] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  funext args; simp [myBaseInterp, h1, h2, h3, h4, h5]

private theorem length_toBEBytes4_flatMap :
    ∀ l : List (BitVec 32), (l.flatMap (toBEBytes 4)).length = 4 * l.length
  | [] => rfl
  | w :: ws => by
    have h4 : (toBEBytes 4 w).length = 4 := by simp [toBEBytes]
    simp only [List.flatMap_cons, List.length_append, length_toBEBytes4_flatMap ws,
      List.length_cons]; omega

theorem length_hmacWith_32 (F : CryptoGames.HMAC.ShaState → HwBytes → CryptoGames.HMAC.ShaState)
    (key data : ByteString) : (hmacWith F key data).length = 32 := by
  unfold hmacWith sha256With; rw [length_toBEBytes4_flatMap, List.Vector.toList_length]

theorem myInterp_total : ExternInterpretationTotalOnUsedSymbols myInterp := by
  rcases cliWitnessInterp_total with ⟨_, _, h3, _, _, _, _, _, _⟩
  refine ⟨fun pk rand _ _ => ⟨myKyberCt pk rand ++ myKyberSsFromRand pk rand,
      by rw [myInterp, interpOfParams_other myBaseInterp myParams kyberEncapsSymbol _ (by decide)]; rfl, by simp⟩,
    fun sk ct _ _ => ⟨myKyberDecapRaw sk ct,
      by rw [myInterp, interpOfParams_other myBaseInterp myParams kyberDecapsSymbol _ (by decide)]; rfl,
      length_myKyberDecapRaw sk ct⟩,
    fun st b hst hb => let ⟨out, hout, hlen⟩ := h3 st b hst hb
      ⟨out, by rw [myInterp, interpOfParams_other myBaseInterp myParams _ _ (by decide),
        myBaseInterp_other (by decide), hout], hlen⟩,
    fun seed hseed => ⟨(myParams.Q.K.keyPair (bytesToVec 64 seed)).toList,
      by unfold myInterp interpOfParams; simp only [beq_self_eq_true, hseed, ↓reduceIte],
      List.Vector.toList_length _⟩,
    fun pk1 rand hrand => ⟨(List.Vector.replicate 960 0#8).toList ++
      (List.Vector.replicate 2080 0#8).toList ++ (List.Vector.replicate 32 1#8).toList, ?_,
      by simp only [List.length_append, List.Vector.toList_length]⟩,
    fun st pk2 hst hpk2 => ⟨(myParams.Q.K.encaps2 (bytesToVec 2080 st) (bytesToVec 1152 pk2)).toList,
      ?_, List.Vector.toList_length _⟩,
    fun sk ct1 ct2 hsk hct1 hct2 => ⟨(myParams.Q.K.decaps (bytesToVec 2400 sk)
      (bytesToVec 960 ct1) (bytesToVec 128 ct2)).toList, ?_, List.Vector.toList_length _⟩,
    fun pk1 pk2 => ?_,
    fun key data _ _ => ⟨hmacWith myParams.C.F key data,
      congrFun (congrFun (hmacFnOf_interpOfParams myBaseInterp myParams) key) data,
      length_hmacWith_32 myParams.C.F key data⟩⟩
  all_goals
    unfold myInterp interpOfParams
    simp only [mlkem768FromSeedSymbol, mlkem768ValidatePkSymbol, mlkem768Encaps1Symbol,
      mlkem768Encaps2Symbol, mlkem768DecapsSymbol, beq_self_eq_true, ↓reduceIte]
    try simp only [*, and_self, ↓reduceIte]
    rfl

end Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase

-- AUTO-BRIDGE BEGIN
namespace Symbolic.Proofs.Tests.CliNonvacuity.Witness
export Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (xorKeyMask xorBlock xorBlock_involutive aesCbcEncrypt_eq_byteSpecs)
export Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (aesCbcDecrypt_eq_byteSpecs aesCbcEncrypt_of_decrypt_xor le_length_aesCbcEncrypt)
export Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (mySha256Raw length_mySha256Raw myKyberCt myKyberSsFromRand myKyberDecapRaw)
export Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (length_myKyberCt length_myKyberSsFromRand length_myKyberDecapRaw myBaseInterp)
export Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (myHooks myParams myInterp isOverriddenBase myBaseInterp_other length_hmacWith_32)
export Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (myInterp_total)
end Symbolic.Proofs.Tests.CliNonvacuity.Witness
-- AUTO-BRIDGE END
