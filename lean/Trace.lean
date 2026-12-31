import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation
import Mathlib.Logic.Equiv.Basic

/-! A sequence of full assignments. High scores are preferred on both sides.
The natural-number clock stays at its final state after step k. -/
namespace Neutral
open Relation
variable {A H : Type}

structure Market (A H : Type) where
  u : A → H → ℕ
  p : H → A → ℕ
  strictU : ∀ d, Function.Injective (u d)
  strictP : ∀ h, Function.Injective (p h)

namespace Market
variable (P : Market A H)

def violated (m : A ≃ H) (d : A) : Prop :=
  ∃ h, P.u d (m d) < P.u d h ∧ P.p h (m.symm h) < P.p h d

def correction (μ ν : A ≃ H) : Prop :=
  (∃ d, P.violated μ d ∧ P.u d (μ d) < P.u d (ν d)) ∧
  ∀ d, P.violated ν d → P.u d (μ d) ≤ P.u d (ν d)

def neutral (μ : A ≃ H) : Prop := ¬∃ ν, P.correction μ ν

end Market

/-- Each nonempty step is a single cycle taking highest-priority willing
applicants within their individual caps. Nothing about graph cuts or
priority neutrality is assumed. -/
structure Trace (P : Market A H) where
  m : ℕ → A ≃ H
  k : ℕ
  done : ∀ r, k ≤ r → m r = m k
  start : ∀ d, ¬ P.violated (m 0) d
  up : ∀ r d, P.u d (m r d) ≤ P.u d (m (r+1) d)
  down : ∀ r h, P.p h ((m (r+1)).symm h) ≤ P.p h ((m r).symm h)
  best : ∀ r i, m r i ≠ m (r+1) i → ∀ d,
    P.u d (m r d) < P.u d (m r i) → P.u d (m r i) ≤ P.u d (m k d) →
    P.p (m r i) d ≤ P.p (m r i) ((m (r+1)).symm (m r i))
  ring : ∀ r (S : Set A), S.Nonempty →
    (∀ i ∈ S, m r i ≠ m (r+1) i ∧ (m (r+1)).symm (m r i) ∈ S) →
    ∀ i, m r i ≠ m (r+1) i → i ∈ S

abbrev Node (A : Type) := ℕ ⊕ A

namespace Trace
variable {P : Market A H} (T : Trace P)

abbrev goal := T.m T.k
def moves (r : ℕ) (i : A) := T.m r i ≠ T.m (r+1) i
def take (r : ℕ) : Equiv.Perm A := (T.m r).trans (T.m (r+1)).symm

/-- The first event reaching a threshold strictly above the initial seat,
or the terminal if it is above the cap. -/
def hit (d : A) (h : H) : Node A → Prop
  | .inl r => P.u d (T.m r d) < P.u d h ∧ P.u d h ≤ P.u d (T.m (r+1) d)
  | .inr i => i = d ∧ P.u d (T.goal d) < P.u d h

/-- Dense semantics. Earlier occurrences are explicit, not an implicit
part of the meaning of a walk. The paper compresses this relation. -/
def edge : Node A → Node A → Prop
  | .inl r, x => ∃ i, T.moves r i ∧
    ((∃ s, x = .inl s ∧ s < r ∧ T.moves s i) ∨
     ∃ d, T.hit d (T.m r i) x ∧
       P.p (T.m r i) (T.take r i) < P.p (T.m r i) d)
  | .inr i, x => (∃ s, x = .inl s ∧ T.moves s i) ∨
    ∃ d, T.hit d (T.goal i) x

def flagged : Prop :=
  ∃ i, P.violated T.goal i ∧ TransGen T.edge (.inr i) (.inr i)

def closed (W : Set (Node A)) : Prop := ∀ ⦃x y⦄, x ∈ W → T.edge x y → y ∈ W

theorem mono (d : A) : Monotone fun r => P.u d (T.m r d) :=
  monotone_nat_of_le_succ (fun r => T.up r d)

theorem anti (h : H) : Antitone fun r => P.p h ((T.m r).symm h) :=
  antitone_nat_of_succ_le (fun r => T.down r h)

theorem cap (t : ℕ) (i : A) : P.u i (T.m t i) ≤ P.u i (T.goal i) := by
  rcases le_total t T.k with h|h
  · exact T.mono i h
  · rw [T.done t h]

theorem floorP (t : ℕ) (h : H) : P.p h (T.goal.symm h) ≤ P.p h ((T.m t).symm h) := by
  rcases le_total t T.k with h'|h'
  · exact T.anti h h'
  · rw [T.done t h']

theorem early {r : ℕ} {i : A} (a : T.moves r i) : r < T.k := by
  by_contra! b
  apply a
  rw [T.done _ b, T.done _ (Nat.le_succ_of_le b)]

theorem strict {r : ℕ} {i : A} (a : T.moves r i) :
    P.u i (T.m r i) < P.u i (T.m (r+1) i) :=
  lt_of_le_of_ne (T.up r i) (fun e => a (P.strictU i e))

@[simp] theorem take_eq (r : ℕ) (i : A) : T.m (r+1) (T.take r i) = T.m r i :=
  (T.m (r+1)).apply_symm_apply _

theorem take_moves {r : ℕ} {i : A} (a : T.moves r i) :
    T.moves r (T.take r i) := by
  intro e
  rw [T.take_eq] at e
  have hi := (T.m r).injective e
  apply a
  have z := T.take_eq r i
  rw [hi] at z
  exact z.symm

theorem hit_move {r : ℕ} {d : A} {h : H} (a : T.hit d h (.inl r)) :
    T.moves r d := by
  have e := lt_of_lt_of_le a.1 a.2
  intro z
  rw [z] at e
  exact lt_irrefl _ e

theorem hit_exists {d : A} {h : H} (b : P.u d (T.m 0 d) < P.u d h) :
    ∃ x, T.hit d h x := by
  by_cases u : P.u d (T.goal d) < P.u d h
  · exact ⟨.inr d, rfl, u⟩
  have ex : ∃ t, P.u d h ≤ P.u d (T.m t d) := ⟨T.k, le_of_not_gt u⟩
  have he := Nat.find_spec ex
  have pos : 0 < Nat.find ex := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0] at he
    exact not_lt_of_ge he b
  refine ⟨.inl (Nat.find ex - 1), lt_of_not_ge (Nat.find_min ex (by omega)), ?_⟩
  rw [Nat.sub_add_cancel pos]
  exact he
#print axioms hit_exists

end Trace
end Neutral
