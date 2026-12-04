/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.RealPrims.CryptoEval
public import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
public import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA

/-!
# Pre-Evaluated SPQR Epoch-0 Salt and Honest Message-Key Literals (`Shard B`)

Proves `encSaltFast_eq`, `encPrkFast_eq`, `akCkFast_eq`, `akMkFast_eq`, and `akIvFast_eq` using
pre-compiled `CryptoEval.hmacSha256Fast` steps.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsB

open CryptoVerification.LibsignalSpqrV1
  (Chain ChainEpochDirection DEFAULT_CHAIN_PARAMS KeyHistory chainNextInfo chainStartInfo
   spqrHkdfWith)
open DY.Libsignal (HwBytes)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (sha256CompressFast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (hmacSha256Fast)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (akCkFast akIvFast akMkFast encPrkFast encSaltFast spqrA2BBytes spqrIdx1Bytes zeroSaltBytes)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (spqrChainKeyFast)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA
  (pqr0Fast_eq pqr0Lit seed0Fast_eq)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

private def spqrStartPrkLit : HwBytes := [
  0x1b#8, 0xad#8, 0x6a#8, 0xe9#8, 0x53#8, 0x24#8, 0xed#8, 0x34#8, 0x11#8, 0x60#8, 0x72#8, 0x2e#8,
  0x65#8, 0x9a#8, 0xa5#8, 0x1d#8, 0xb7#8, 0x36#8, 0x1a#8, 0xfd#8, 0x4a#8, 0xcd#8, 0xf0#8, 0x5c#8,
  0x03#8, 0xf1#8, 0xb3#8, 0x70#8, 0x9e#8, 0xa1#8, 0x46#8, 0xe1#8
]

@[expose] def spqrNext0Lit : HwBytes := [
  0x07#8, 0xa9#8, 0x8e#8, 0xe2#8, 0x90#8, 0xb3#8, 0x55#8, 0x73#8, 0xaf#8, 0x56#8, 0xb3#8, 0xf2#8,
  0x49#8, 0xfc#8, 0x41#8, 0x0b#8, 0x7d#8, 0xf2#8, 0x32#8, 0xb2#8, 0x99#8, 0xe0#8, 0x5d#8, 0x47#8,
  0x19#8, 0x20#8, 0x4c#8, 0xa9#8, 0x8d#8, 0xe9#8, 0x67#8, 0xf3#8
]

private def spqrNextPrkLit : HwBytes := [
  0x6f#8, 0x53#8, 0xc9#8, 0xa6#8, 0x67#8, 0x65#8, 0xda#8, 0xdb#8, 0x37#8, 0xb2#8, 0x69#8, 0x31#8,
  0xfd#8, 0x99#8, 0x1c#8, 0xaf#8, 0xdf#8, 0xc1#8, 0x32#8, 0xc1#8, 0x61#8, 0x4d#8, 0x99#8, 0x2c#8,
  0x0b#8, 0xa5#8, 0xac#8, 0xcd#8, 0x06#8, 0xe8#8, 0xc4#8, 0xd6#8
]

@[expose] def encSaltLit : HwBytes := [
  0xb5#8, 0x39#8, 0x9b#8, 0x21#8, 0x32#8, 0x11#8, 0xf1#8, 0x88#8, 0x7f#8, 0x0f#8, 0xc5#8, 0x85#8,
  0x35#8, 0xe0#8, 0x76#8, 0x77#8, 0x5a#8, 0xaf#8, 0xf1#8, 0x29#8, 0x9a#8, 0x41#8, 0x82#8, 0x83#8,
  0xe1#8, 0x87#8, 0xa9#8, 0xa7#8, 0x1a#8, 0xc6#8, 0xa7#8, 0xdc#8
]

@[expose] def encPrkLit : HwBytes := [
  0xec#8, 0x28#8, 0xfc#8, 0x96#8, 0x69#8, 0xc7#8, 0xc6#8, 0x80#8, 0x23#8, 0x46#8, 0xd9#8, 0xbd#8,
  0xd3#8, 0x3f#8, 0x6f#8, 0xcf#8, 0x16#8, 0x81#8, 0x7b#8, 0x4f#8, 0x3b#8, 0xcc#8, 0xb8#8, 0x5f#8,
  0xb9#8, 0x83#8, 0x4e#8, 0xc1#8, 0x45#8, 0x28#8, 0x7b#8, 0xfd#8
]

@[expose] def akCkLit : HwBytes := [
  0x51#8, 0xaa#8, 0xae#8, 0x66#8, 0x65#8, 0xa2#8, 0xfd#8, 0x42#8, 0x8b#8, 0xd8#8, 0x9d#8, 0xc9#8,
  0x2b#8, 0x29#8, 0x91#8, 0x6b#8, 0x03#8, 0xad#8, 0x4f#8, 0x38#8, 0x19#8, 0x9f#8, 0xab#8, 0x5a#8,
  0x16#8, 0x91#8, 0xad#8, 0x1f#8, 0x93#8, 0xd8#8, 0x5c#8, 0x67#8
]

@[expose] def akMkLit : HwBytes := [
  0x14#8, 0x03#8, 0xbc#8, 0x82#8, 0x77#8, 0x8f#8, 0xd9#8, 0x48#8, 0x9d#8, 0xef#8, 0x43#8, 0x69#8,
  0xb2#8, 0xb2#8, 0xa4#8, 0x2e#8, 0x1e#8, 0xba#8, 0xb7#8, 0x13#8, 0x99#8, 0x68#8, 0x7b#8, 0x02#8,
  0x47#8, 0x63#8, 0xc8#8, 0x97#8, 0xeb#8, 0x86#8, 0x06#8, 0xfa#8
]

@[expose] def akIvLit : HwBytes := [
  0x26#8, 0xc3#8, 0x6f#8, 0x73#8, 0x89#8, 0x1a#8, 0x0a#8, 0x3f#8, 0x76#8, 0xee#8, 0xdb#8, 0xcb#8,
  0x35#8, 0x7a#8, 0xca#8, 0xb7#8, 0xcc#8, 0x06#8, 0x8a#8, 0x02#8, 0x9b#8, 0xa9#8, 0x4c#8, 0xa6#8,
  0x3b#8, 0x29#8, 0xbf#8, 0x0d#8, 0x65#8, 0x67#8, 0xb8#8, 0x7a#8
]

private theorem hmacWith_eq_fast (k m : HwBytes) :
    CryptoGames.HMAC.hmacWith sha256CompressFast k m = hmacSha256Fast k m := by
  change ByteSpecs.hmacWith sha256CompressFast k m = hmacSha256Fast k m
  unfold hmacSha256Fast
  simp only [forceListBV8_eq, id_eq]

private theorem spqrStartPrk_eq : hmacSha256Fast zeroSaltBytes pqr0Lit = spqrStartPrkLit := by
  decide +kernel

private theorem spqrNextPrk_eq : hmacSha256Fast zeroSaltBytes spqrNext0Lit = spqrNextPrkLit := by
  decide +kernel

private def spqrNext0 (k : HwBytes) : HwBytes :=
  ((spqrHkdfWith sha256CompressFast (List.replicate 32 0#8) k chainStartInfo 96).drop 32).take 32

private theorem spqrNext0_pqr0_eq : spqrNext0 pqr0Lit = spqrNext0Lit := by
  unfold spqrNext0 spqrHkdfWith CryptoGames.HKDF.hkdfExpand
  have hdiv : (96 + 31) / 32 = 3 := rfl
  have hz : List.replicate 32 0#8 = zeroSaltBytes := rfl
  rw [hdiv, hz]
  simp only [CryptoGames.HKDF.hkdfBlocks, List.nil_append, List.cons_append, List.getLastD,
    List.getLast_singleton, List.getLast_cons_cons, List.flatten, hmacWith_eq_fast,
    spqrStartPrk_eq]
  decide +kernel

private def firstA2BMk (k : HwBytes) : HwBytes :=
  ((spqrHkdfWith sha256CompressFast (List.replicate 32 0#8) (spqrNext0 k)
    (CryptoGames.HMAC.toBEBytes 4 1#32 ++ chainNextInfo) 64).drop 32).take 32

private theorem firstA2BMk_pqr0_eq : firstA2BMk pqr0Lit = encSaltLit := by
  unfold firstA2BMk spqrHkdfWith CryptoGames.HKDF.hkdfExpand
  have hdiv : (64 + 31) / 32 = 2 := rfl
  have hz : List.replicate 32 0#8 = zeroSaltBytes := rfl
  rw [spqrNext0_pqr0_eq, hdiv, hz]
  simp only [CryptoGames.HKDF.hkdfBlocks, List.nil_append, List.cons_append, List.getLastD,
    List.getLast_singleton, List.flatten, hmacWith_eq_fast, spqrNextPrk_eq]
  decide +kernel

private def chain0A2BSwitched (k : HwBytes) : Chain :=
  let genr8r := spqrHkdfWith sha256CompressFast (List.replicate 32 0#8) k chainStartInfo 96
  { dir := .b2a
    currentEpoch := 0#64
    sendEpoch := 0#64
    links := [{ send := Chain.cedForDirection genr8r .b2a
                recv := Chain.cedForDirection genr8r .a2b }]
    nextRoot := genr8r.take 32
    params := DEFAULT_CHAIN_PARAMS.intoPb }

private theorem keyAdvanceLoop_zero_one (next0 : HwBytes) :
    ChainEpochDirection.keyAdvanceLoop (spqrHkdfWith sha256CompressFast)
      { ctr := 0#32, next := next0, prev := KeyHistory.new } 1#32 DEFAULT_CHAIN_PARAMS.intoPb =
      .ok { ctr := 0#32, next := next0, prev := KeyHistory.new } := by
  unfold ChainEpochDirection.keyAdvanceLoop
  rfl

private theorem chain0A2BSwitched_recvKey_one {k : HwBytes} (hk : (spqrNext0 k).length = 32) :
    ∃ c', (chain0A2BSwitched k).recvKey (spqrHkdfWith sha256CompressFast) 0#64 1#32 =
      .ok (c', firstA2BMk k) := by
  have hkey :
      ChainEpochDirection.key (spqrHkdfWith sha256CompressFast)
        { ctr := 0#32, next := spqrNext0 k, prev := KeyHistory.new } 1#32
        DEFAULT_CHAIN_PARAMS.intoPb =
      .ok ({ ctr := 1#32
             next := (spqrHkdfWith sha256CompressFast (List.replicate 32 0#8) (spqrNext0 k)
               (CryptoGames.HMAC.toBEBytes 4 1#32 ++ chainNextInfo) 64).take 32
             prev := KeyHistory.new }, firstA2BMk k) := by
    unfold ChainEpochDirection.key
    have h1 : ¬ (1#32 < 0#32) := by decide +kernel
    have h2 : (1#32 == 0#32) = false := rfl
    have h3 : ¬ (1#32 - 0#32 > DEFAULT_CHAIN_PARAMS.intoPb.maxJumpOrDefault) := by decide +kernel
    have h4 : ¬ ((0#32).toNat + DEFAULT_CHAIN_PARAMS.intoPb.maxOooKeysOrDefault.toNat ≥ 2 ^ 32) := by
      decide +kernel
    have h5 : ¬ (1#32 > 0#32 + DEFAULT_CHAIN_PARAMS.intoPb.maxOooKeysOrDefault) := by decide +kernel
    simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
    rw [keyAdvanceLoop_zero_one (spqrNext0 k)]
    dsimp only [KeyHistory.gc, KeyHistory.new, CryptoVerification.LibsignalSpqrV1.ChainResult.ofPanic,
      Pure.pure, Except.pure, ↓reduceIte]
    have hnk : ChainEpochDirection.nextKeyInternal (spqrHkdfWith sha256CompressFast)
        (spqrNext0 k) 0#32 =
        .ok ((spqrHkdfWith sha256CompressFast (List.replicate 32 0#8) (spqrNext0 k)
          (CryptoGames.HMAC.toBEBytes 4 1#32 ++ chainNextInfo) 64).take 32, 1#32,
          (1#32, firstA2BMk k)) := by
      unfold ChainEpochDirection.nextKeyInternal firstA2BMk
      rw [hk]
      rfl
    rw [hnk]
    rfl
  unfold Chain.recvKey
  have h0 : (0#64 == 0#64 && 1#32 == 0#32) = false := rfl
  have hep : (chain0A2BSwitched k).epochIdx 0#64 = .ok 0 := by
    unfold Chain.epochIdx chain0A2BSwitched; simp
  have hlink : (chain0A2BSwitched k).links[0]? =
      some { send := Chain.cedForDirection
               (spqrHkdfWith sha256CompressFast (List.replicate 32 0#8) k chainStartInfo 96) .b2a
             recv := { ctr := 0#32, next := spqrNext0 k, prev := KeyHistory.new } } := rfl
  have hparams : (chain0A2BSwitched k).params = DEFAULT_CHAIN_PARAMS.intoPb := rfl
  simp only [h0, hep, Bool.false_eq_true, ↓reduceIte,
    CryptoVerification.LibsignalSpqrV1.ChainResult.ofError, Bind.bind, Except.bind]
  rw [hlink]
  dsimp only
  rw [hparams, hkey]
  exact ⟨_, rfl⟩

private theorem spqrChainKeyFast_a2b_idx1 {k : HwBytes} (hk : (spqrNext0 k).length = 32) :
    spqrChainKeyFast k spqrA2BBytes spqrIdx1Bytes = firstA2BMk k := by
  have hbase : spqrChainKeyFast k spqrA2BBytes spqrIdx1Bytes =
      match (chain0A2BSwitched k).recvKey (spqrHkdfWith sha256CompressFast) 0#64 1#32 with
      | .ok (_, key) => key
      | .error _ => [] := rfl
  rw [hbase]
  obtain ⟨c', hc'⟩ := chain0A2BSwitched_recvKey_one hk
  rw [hc']

theorem encSaltFast_eq : encSaltFast = encSaltLit := by
  have hlen : (spqrNext0 pqr0Lit).length = 32 := by
    rw [spqrNext0_pqr0_eq]; decide +kernel
  unfold encSaltFast
  rw [pqr0Fast_eq, spqrChainKeyFast_a2b_idx1 hlen, firstA2BMk_pqr0_eq]
  decide +kernel

theorem encPrkFast_eq : encPrkFast = encPrkLit := by
  unfold encPrkFast; rw [encSaltFast_eq, seed0Fast_eq]; decide +kernel

theorem akCkFast_eq : akCkFast = akCkLit := by
  unfold akCkFast; rw [encPrkFast_eq]; decide +kernel

theorem akMkFast_eq : akMkFast = akMkLit := by
  unfold akMkFast; rw [encPrkFast_eq]; decide +kernel

theorem akIvFast_eq : akIvFast = akIvLit := by
  unfold akIvFast; rw [encPrkFast_eq]; decide +kernel

end

end Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsB
