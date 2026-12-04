/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2DagWalk
public import BugInjection.Proofs.Spec.RealPrims.NoCollision

/-!
# Definitions for the 157-Node Real-Primitive DAG and Row-1 SPQR Evaluators (`PromotedPrekeyHeadersCli`)
-/

set_option autoImplicit false
set_option maxRecDepth 200000

open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders

@[expose] public section

open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (canonicalVariation)
open DY.Libsignal.Composed.Refinement (clamp leBytes trWireBytes spqrKeyBytes ofByteArray preKeySpqrIndex)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberPk compKyberE1 compKyberCt1 compKyberSs1 compKyberSk)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits
  (mlkemSeed1 mlkemDk1 mlkemDk1_length)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (sha256CompressFast)
open Symbolic.Swarm.SHARED.HookAuth (hmacFnOfSha)
open Symbolic.Swarm.SHARED.SpqrBytes (spqrSendB)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (hmacSha256Fast aesCbcEncryptFast x25519PubBytesFast x25519DhBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.Mlkem768Eval
  (mlkem768Encaps2Fast mlkem768ValidPkFast)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (spqrInitFast spqrChainKeyFast)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (emptyTrie foldl_memoTrie_mem forceTrieOnce forceTrieOnce_eq trieBucket trieInsert)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (firstTwoBytesKey)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

abbrev pphDagSize : Nat := 157

def x25519PubBytesFast443 (s : HwBytes) : HwBytes :=
  forceListBV8 (clamp s) fun sc =>
  forceListBV8
    (Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519.x25519PubFast
      (DY.Libsignal.Composed.Refinement.Cli.ElfGuard.vec32 sc)).toList id

def x25519DhBytesFast443 (s p : HwBytes) : HwBytes :=
  forceListBV8 (clamp s) fun sc =>
  forceListBV8 p fun p =>
  forceListBV8
    (Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519.x25519DhFast
      (DY.Libsignal.Composed.Refinement.Cli.ElfGuard.vec32 sc)
      (DY.Libsignal.Composed.Refinement.Cli.ElfGuard.vec32 p)).toList id

theorem x25519PubBytesFast443_eq (s : HwBytes) :
    x25519PubBytesFast443 s = x25519PubBytesFast s := by
  unfold x25519PubBytesFast443 x25519PubBytesFast
  simp only [forceListBV8_eq, id_eq,
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519.x25519PubFast_eq_ref]

theorem x25519DhBytesFast443_eq (s p : HwBytes) :
    x25519DhBytesFast443 s p = x25519DhBytesFast s p := by
  unfold x25519DhBytesFast443 x25519DhBytesFast
  simp only [forceListBV8_eq, id_eq,
    Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519.x25519DhFast_eq_ref]

def pphB141 : HwBytes := [0x30#8, 0x3c#8, 0xa5#8, 0xc5#8, 0x8f#8, 0x2a#8, 0x0a#8, 0xd3#8, 0xca#8, 0x30#8, 0x89#8, 0x9d#8, 0xeb#8, 0x2a#8, 0x85#8, 0x3e#8, 0x27#8, 0xfe#8, 0xfd#8, 0x08#8, 0x17#8, 0x6f#8, 0x2f#8, 0x58#8, 0x33#8, 0x66#8, 0x7b#8, 0xd6#8, 0xcd#8, 0x9c#8, 0x7e#8, 0x9a#8]
def pphB142 : HwBytes := [0xb9#8, 0x89#8, 0xab#8, 0xab#8, 0xe2#8, 0x09#8, 0x04#8, 0x67#8, 0x2b#8, 0x5f#8, 0x9e#8, 0x9b#8, 0xc9#8, 0x57#8, 0x46#8, 0x1e#8, 0x2b#8, 0x16#8, 0xc1#8, 0xad#8, 0x71#8, 0x6b#8, 0x6f#8, 0xe7#8, 0xa9#8, 0x2d#8, 0xd0#8, 0x1f#8, 0x41#8, 0x0d#8, 0x7e#8, 0xe9#8]
def pphB143 : HwBytes := [0xb9#8, 0x89#8, 0xab#8, 0xab#8, 0xe2#8, 0x09#8, 0x04#8, 0x67#8, 0x2b#8, 0x5f#8, 0x9e#8, 0x9b#8, 0xc9#8, 0x57#8, 0x46#8, 0x1e#8, 0x2b#8, 0x16#8, 0xc1#8, 0xad#8, 0x71#8, 0x6b#8, 0x6f#8, 0xe7#8, 0xa9#8, 0x2d#8, 0xd0#8, 0x1f#8, 0x41#8, 0x0d#8, 0x7e#8, 0xe9#8, 0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x4d#8, 0x65#8, 0x73#8, 0x73#8, 0x61#8, 0x67#8, 0x65#8, 0x4b#8, 0x65#8, 0x79#8, 0x73#8, 0x02#8]
def pphB144 : HwBytes := [0x72#8, 0x93#8, 0xbc#8, 0x30#8, 0xb1#8, 0x41#8, 0xbf#8, 0x1b#8, 0x76#8, 0x30#8, 0x6b#8, 0x86#8, 0x2d#8, 0x45#8, 0xdc#8, 0x3c#8, 0x98#8, 0x08#8, 0x66#8, 0xfc#8, 0xf9#8, 0x3c#8, 0x20#8, 0x1b#8, 0x0d#8, 0x10#8, 0x5a#8, 0x64#8, 0xa9#8, 0xee#8, 0xa2#8, 0x0e#8]
def pphB145 : HwBytes := [0x72#8, 0x93#8, 0xbc#8, 0x30#8, 0xb1#8, 0x41#8, 0xbf#8, 0x1b#8, 0x76#8, 0x30#8, 0x6b#8, 0x86#8, 0x2d#8, 0x45#8, 0xdc#8, 0x3c#8, 0x98#8, 0x08#8, 0x66#8, 0xfc#8, 0xf9#8, 0x3c#8, 0x20#8, 0x1b#8, 0x0d#8, 0x10#8, 0x5a#8, 0x64#8, 0xa9#8, 0xee#8, 0xa2#8, 0x0e#8, 0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x4d#8, 0x65#8, 0x73#8, 0x73#8, 0x61#8, 0x67#8, 0x65#8, 0x4b#8, 0x65#8, 0x79#8, 0x73#8, 0x03#8]
def pphB146 : HwBytes := [0x42#8, 0x0f#8, 0xb8#8, 0x43#8, 0xc0#8, 0x0d#8, 0xc1#8, 0x1a#8, 0x32#8, 0xf2#8, 0x10#8, 0xf7#8, 0x6c#8, 0x17#8, 0x43#8, 0x88#8, 0x9d#8, 0x95#8, 0x79#8, 0x68#8, 0xdc#8, 0x67#8, 0x52#8, 0x0f#8, 0x26#8, 0x02#8, 0x3c#8, 0x20#8, 0x3a#8, 0x79#8, 0xf5#8, 0xba#8]
def pphB147 : HwBytes := [0x82#8, 0x58#8, 0x40#8, 0xa2#8, 0x9a#8, 0xcf#8, 0x02#8, 0x47#8, 0xc1#8, 0x05#8, 0x9b#8, 0x03#8, 0x79#8, 0x68#8, 0x54#8, 0x07#8, 0xeb#8, 0xc6#8, 0x60#8, 0xfd#8, 0x28#8, 0x1c#8, 0x6c#8, 0xd9#8, 0x8b#8, 0xd5#8, 0x53#8, 0x69#8, 0x05#8, 0x6e#8, 0x61#8, 0xf9#8]
def pphB148 : HwBytes := [0x82#8, 0x58#8, 0x40#8, 0xa2#8, 0x9a#8, 0xcf#8, 0x02#8, 0x47#8]
def pphB149 : HwBytes := [0x59#8, 0x42#8, 0x0e#8, 0xad#8, 0x19#8, 0xfa#8, 0x5c#8, 0xf4#8, 0xb1#8, 0xfc#8, 0x39#8, 0xbb#8, 0xe9#8, 0x33#8, 0x99#8, 0x42#8, 0x60#8, 0x37#8, 0xab#8, 0xfd#8, 0xd2#8, 0x96#8, 0x3d#8, 0x21#8, 0x56#8, 0x28#8, 0xfc#8, 0xcd#8, 0xed#8, 0x37#8, 0xab#8, 0x78#8]
def pphB150 : HwBytes := [0x9c#8, 0x1a#8, 0x1a#8, 0x15#8, 0xa3#8, 0x4e#8, 0xed#8, 0xfe#8, 0x41#8, 0xb3#8, 0x29#8, 0xdf#8, 0xc6#8, 0xf8#8, 0x54#8, 0x8c#8, 0xc8#8, 0xec#8, 0x75#8, 0xf9#8, 0x37#8, 0x75#8, 0xaf#8, 0xf9#8, 0x39#8, 0x65#8, 0xd7#8, 0x1b#8, 0x86#8, 0xc3#8, 0x3c#8, 0xee#8]
def pphB151 : HwBytes := [0x9c#8, 0x1a#8, 0x1a#8, 0x15#8, 0xa3#8, 0x4e#8, 0xed#8, 0xfe#8, 0x41#8, 0xb3#8, 0x29#8, 0xdf#8, 0xc6#8, 0xf8#8, 0x54#8, 0x8c#8, 0xc8#8, 0xec#8, 0x75#8, 0xf9#8, 0x37#8, 0x75#8, 0xaf#8, 0xf9#8, 0x39#8, 0x65#8, 0xd7#8, 0x1b#8, 0x86#8, 0xc3#8, 0x3c#8, 0xee#8, 0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x4d#8, 0x65#8, 0x73#8, 0x73#8, 0x61#8, 0x67#8, 0x65#8, 0x4b#8, 0x65#8, 0x79#8, 0x73#8, 0x02#8]
def pphB152 : HwBytes := [0x4d#8, 0xd4#8, 0xee#8, 0x91#8, 0x7f#8, 0x50#8, 0x56#8, 0xd2#8, 0x4c#8, 0x87#8, 0x52#8, 0x00#8, 0x4f#8, 0xf5#8, 0xe3#8, 0x28#8, 0x1b#8, 0xd4#8, 0x10#8, 0x19#8, 0x2f#8, 0x3e#8, 0x2a#8, 0x79#8, 0xd8#8, 0x37#8, 0x71#8, 0xab#8, 0xf3#8, 0x65#8, 0x82#8, 0x02#8]
def pphB153 : HwBytes := [0x4d#8, 0xd4#8, 0xee#8, 0x91#8, 0x7f#8, 0x50#8, 0x56#8, 0xd2#8, 0x4c#8, 0x87#8, 0x52#8, 0x00#8, 0x4f#8, 0xf5#8, 0xe3#8, 0x28#8, 0x1b#8, 0xd4#8, 0x10#8, 0x19#8, 0x2f#8, 0x3e#8, 0x2a#8, 0x79#8, 0xd8#8, 0x37#8, 0x71#8, 0xab#8, 0xf3#8, 0x65#8, 0x82#8, 0x02#8, 0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x4d#8, 0x65#8, 0x73#8, 0x73#8, 0x61#8, 0x67#8, 0x65#8, 0x4b#8, 0x65#8, 0x79#8, 0x73#8, 0x03#8]
def pphB154 : HwBytes := [0x86#8, 0x8d#8, 0xc0#8, 0xc0#8, 0xd6#8, 0xf0#8, 0x0e#8, 0xad#8, 0xea#8, 0xde#8, 0xde#8, 0x41#8, 0x17#8, 0x23#8, 0x4d#8, 0x86#8, 0x18#8, 0x79#8, 0xc4#8, 0x94#8, 0x9a#8, 0x2a#8, 0x27#8, 0xee#8, 0x23#8, 0xfa#8, 0x05#8, 0xb6#8, 0xb8#8, 0xca#8, 0xa8#8, 0x4f#8]
def pphB155 : HwBytes := [0xda#8, 0xee#8, 0x65#8, 0xe5#8, 0xe1#8, 0xd1#8, 0xb7#8, 0x5d#8, 0xc2#8, 0x2c#8, 0xc3#8, 0x03#8, 0xac#8, 0x9a#8, 0x69#8, 0xc6#8, 0x41#8, 0x42#8, 0x12#8, 0xd4#8, 0x9e#8, 0x7e#8, 0x2c#8, 0x5a#8, 0x6e#8, 0x18#8, 0x7c#8, 0x56#8, 0x0f#8, 0x28#8, 0x4a#8, 0x25#8]
def pphB156 : HwBytes := [0xda#8, 0xee#8, 0x65#8, 0xe5#8, 0xe1#8, 0xd1#8, 0xb7#8, 0x5d#8]

def pphOp (id : Nat) : DagOp :=
  if Nat.ble 127 id && !Nat.ble 141 id then .lit [] else dagOp id

def pphExtraTree : Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagTree.BinTree HwBytes :=
  .branch
    (.branch
      (.branch (.branch (.leaf pphB141) (.leaf pphB149))
               (.branch (.leaf pphB145) (.leaf pphB153)))
      (.branch (.branch (.leaf pphB143) (.leaf pphB151))
               (.branch (.leaf pphB147) (.leaf pphB155))))
    (.branch
      (.branch (.branch (.leaf pphB142) (.leaf pphB150))
               (.branch (.leaf pphB146) (.leaf pphB154)))
      (.branch (.branch (.leaf pphB144) (.leaf pphB152))
               (.branch (.leaf pphB148) (.leaf pphB156))))

def pphBytes (id : Nat) : HwBytes :=
  if !Nat.ble 127 id then dagBytes id
  else if !Nat.ble 141 id then []
  else if !Nat.ble 157 id then
    (Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagTree.btGet 4 pphExtraTree (id - 141)).getD []
  else []

def realNodeOk157 (id : Nat) : Bool :=
  let v := pphBytes id
  (pphOp id).childrenLt id &&
  (!(pphOp id).isAI || (Nat.ble 8 v.length && !endsWith0100 v)) &&
  match pphOp id with
  | .rand _ sz => !Nat.beq sz 0
  | .lit bs => v == bs
  | .concat l r => v == pphBytes l ++ pphBytes r
  | .dhPk s => Nat.beq (pphBytes s).length 32 && v == x25519PubBytesFast443 (pphBytes s)
  | .dh pk sk =>
      Nat.beq (pphBytes sk).length 32 && Nat.beq (pphBytes pk).length 32 &&
      v == x25519DhBytesFast443 (pphBytes sk) (pphBytes pk)
  | .kdf a b => v == hmacSha256Fast (pphBytes a) (pphBytes b)
  | .symEncPt k iv _ ptBs =>
      Nat.beq (pphBytes k).length 32 && Nat.ble 16 (pphBytes iv).length &&
      v == aesCbcEncryptFast (pphBytes k) (pphBytes iv) ptBs
  | .trunc8 a => v == (pphBytes a).take 8
  | .trWire ver rk cnt prev ct pq addr =>
      v == trWireBytes addr canonicalVariation
        { version := ver.toNat, ratchetKey := pphBytes rk, counter := cnt.toNat,
          previousCounter := prev.toNat, ciphertext := pphBytes ct } (pphBytes pq)
  | .kemEncap p e =>
      pphBytes p == compKyberPk && pphBytes e == compKyberE1 && v == compKyberCt1
  | .kemSS p e =>
      pphBytes p == compKyberPk && pphBytes e == compKyberE1 && v == compKyberSs1

def pphPairwiseNoCollide : Bool :=
  forceTrieOnce
    ((List.range 157).foldl (fun mt i => trieInsert mt (firstTwoBytesKey (pphBytes i)) i) (emptyTrie 8))
    fun mt =>
      (List.range 157).all fun i =>
        (trieBucket mt (firstTwoBytesKey (pphBytes i))).all fun j =>
          Nat.beq i j || (!(pphOp i).isAI && !(pphOp j).isAI) || !(pphBytes i == pphBytes j)

def mlkem768FastRow1 : CryptoVerification.LibsignalSpqrV1.MlKem where
  keyPair seed :=
    if seed.toList == mlkemSeed1 then ⟨mlkemDk1, mlkemDk1_length⟩
    else List.Vector.replicate 2400 0#8
  encaps1 _ _ := none
  encaps2 es ek := CryptoGames.MLKEM.toByteVec 128 (mlkem768Encaps2Fast es.toList ek.toList)
  decaps _ _ _ := List.Vector.replicate 32 0#8
  validPk hdr ek :=
    if hdr == (mlkemDk1.drop 2304).take 64 && ek == (mlkemDk1.drop 1152).take 1152 then true
    else mlkem768ValidPkFast hdr ek

def spqrSendRow1Fast (st coins : HwBytes) : Option (HwBytes × HwBytes × HwBytes) :=
  spqrSendB sha256CompressFast mlkem768FastRow1 (hmacFnOfSha sha256CompressFast) st coins

end

end Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders
