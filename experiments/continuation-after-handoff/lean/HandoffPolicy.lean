import Becoming.EndogenousHeadroomDP

/-! AI-written finite handoff instance of the existing P1 minimax headroom algorithm.
The physical transitions retain their receipts even when the pricing alphabet omits one. -/

namespace HandoffPolicy

open Becoming.EndogenousHeadroomDP

inductive World where | a | b deriving BEq
inductive Probe where | inspect deriving BEq
inductive Receipt where | a | b | unknown deriving BEq
inductive Remedy where | a | b | both

structure Profile where
  witness : Bool
  grantB : Bool
  omitB : Bool

def worlds : List World := [.a, .b]
def probes : List Probe := [.inspect]
def remedies : List Remedy := [.a, .b, .both]
def receipts : List Receipt := [.a, .b, .unknown]

def pricingReceipts (p : Profile) : List Receipt :=
  if p.omitB then [.a, .unknown] else receipts

def inspectReceipt (witness : Bool) (world : World) : Receipt :=
  if witness then
    match world with
    | .a => .a
    | .b => .b
  else .unknown

def transitions (p : Profile) : List (TransEntry World Probe Receipt) :=
  worlds.map fun w => (w, .inspect, inspectReceipt p.witness w, 1, w)

def remedyDebit (p : Profile) (remedy : Remedy) (world : World) : ExtNat :=
  match remedy with
  | .a =>
    match world with
    | .a => .fin 1
    | .b => .inf
  | .b =>
    match world with
    | .a => .inf
    | .b => cond p.grantB (.fin 1) .inf
  | .both => cond p.grantB (.fin 3) .inf

def initialDebit (_ : World) : Option Nat := some 0

def policy (p : Profile) : Strategy Probe Receipt Remedy 1 :=
  synthStrategy probes (pricingReceipts p) remedies worlds (remedyDebit p) (transitions p)
    (· == ·) (· == ·) (· == ·) .inspect .a 1 initialDebit

def value (p : Profile) : ExtNat :=
  V probes (pricingReceipts p) remedies worlds (remedyDebit p) (transitions p)
    (· == ·) (· == ·) (· == ·) 1 initialDebit

def cost (p : Profile) : ExtNat :=
  stratCost (pricingReceipts p) worlds (remedyDebit p) (transitions p)
    (· == ·) (· == ·) (· == ·) (policy p) initialDebit

end HandoffPolicy
