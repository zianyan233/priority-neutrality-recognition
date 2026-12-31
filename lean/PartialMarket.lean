import Proposals
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

/-! Partial lists and vacancies, including an explicit normalization
argument. Scores are high for preferred outcomes, none is the outside. -/
namespace Neutral

abbrev Partial (A H : Type) := A → Option H

structure School (A H : Type) where
  u : A → Option H → ℕ
  p : H → A → ℕ
  strictU : ∀ i, Function.Injective (u i)
  strictP : ∀ h, Function.Injective (p h)

namespace School
open Finset
open scoped Classical
variable {A H : Type} (P : School A H)
variable {μ ν : Partial A H}

def feasible (ν : Partial A H) : Prop :=
  ∀ ⦃i j h⦄, ν i = some h → ν j = some h → i = j

def acceptable (ν : Partial A H) := ∀ i, P.u i none ≤ P.u i (ν i)

/-- The universal condition is vacuous at an empty institution. -/
def violated (ν : Partial A H) (i : A) : Prop :=
  ∃ h, P.u i (ν i) < P.u i (some h) ∧
    ∀ j, ν j = some h → P.p h j < P.p h i

def correction (μ ν : Partial A H) : Prop :=
  feasible ν ∧ (∃ d, P.violated μ d ∧ P.u d (μ d) < P.u d (ν d)) ∧
  ∀ d, P.violated ν d → P.u d (μ d) ≤ P.u d (ν d)

def neutral (μ : Partial A H) : Prop := ¬ ∃ ν, P.correction μ ν

def covered (μ ν : Partial A H) : Prop :=
  ∀ i, P.u i (ν i) < P.u i (μ i) → ∀ h, P.u i (ν i) < P.u i (some h) →
    ∀ j, ν j = some h → P.p h i ≤ P.p h j

def advance (μ ν : Partial A H) : Prop := ∀ i, P.u i (μ i) ≤ P.u i (ν i)

theorem drop (c : P.correction μ ν) :
    ∃ w : Partial A H, feasible w ∧ P.acceptable w ∧ P.advance ν w ∧ P.covered μ w := by
  let w : Partial A H := fun i => if P.u i none ≤ P.u i (ν i) then ν i else none
  have old : ∀ i h, w i = some h → ν i = some h := by
    intro i h e
    unfold w at e
    split at e
    · exact e
    · contradiction
  have hi (i : A) : P.u i none ≤ P.u i (w i) ∧ P.u i (ν i) ≤ P.u i (w i) := by
    unfold w
    split
    next h => exact ⟨h, le_rfl⟩
    next h => exact ⟨le_rfl, le_of_not_ge h⟩
  refine ⟨w, fun i j h e z => c.1 (old i h e) (old j h z), fun i => (hi i).1,
    fun i => (hi i).2, ?_⟩
  intro i l h b j o
  by_contra! p
  have v : P.violated ν i := by
    refine ⟨h, lt_of_le_of_lt (hi i).2 b, fun k z => ?_⟩
    rwa [c.1 z (old j h o)]
  exact not_lt_of_ge ((c.2.2 i v).trans (hi i).2) l

theorem repair [Fintype A] (f : feasible ν) (a : P.acceptable ν) (q : P.covered μ ν)
    (bad : ∃ i, P.violated ν i ∧ P.u i (ν i) < P.u i (μ i)) :
    ∃ w : Partial A H, feasible w ∧ P.acceptable w ∧ P.advance ν w ∧
      P.covered μ w ∧ ∃ d, P.u d (ν d) < P.u d (w d) := by
  obtain ⟨i, ⟨h, u, p⟩, l⟩ := bad
  have vacant : ∀ j, ν j ≠ some h := fun j o => not_lt_of_ge (q i l h u j o) (p j o)
  let B := univ.filter fun j => P.u j (ν j) < P.u j (μ j) ∧ P.u j (ν j) < P.u j (some h)
  obtain ⟨d, hd, high⟩ := B.exists_max_image (P.p h)
    ⟨i, mem_filter.mpr ⟨mem_univ _, l, u⟩⟩
  have better := (mem_filter.mp hd).2.2
  let w : Partial A H := fun k => if k = d then some h else ν k
  have new : w d = some h := ite_eq_left rfl
  have old (k : A) (ne : k ≠ d) : w k = ν k := ite_eq_right ne
  have imp : P.advance ν w := by
    intro j
    by_cases e : j = d
    · rw [e, new]; exact better.le
    · rw [old j e]
  refine ⟨w, ?_, fun j => (a j).trans (imp j), imp, ?_, d, by rwa [new]⟩
  · intro j k g x y
    by_cases b : j = d
    · subst j
      rw [new] at x
      by_contra n
      exact vacant k ((old k (Ne.symm n)).symm.trans (y.trans x.symm))
    · rw [old j b] at x
      by_cases z : k = d
      · subst k
        rw [new] at y
        exact False.elim (vacant j (x.trans y.symm))
      · rw [old k z] at y
        exact f x y
  · intro j z g v k o
    have loss := lt_of_le_of_lt (imp j) z
    have wants := lt_of_le_of_lt (imp j) v
    by_cases b : k = d
    · subst k
      rw [new] at o
      obtain rfl := Option.some.inj o
      exact high j (mem_filter.mpr ⟨mem_univ _, loss, wants⟩)
    · rw [old k b] at o
      exact q j loss g wants k o

theorem normalize [Fintype A] [Fintype H] (c : P.correction μ ν) :
    ∃ w, P.correction μ w ∧ P.acceptable w := by
  let B := univ.filter fun w : Partial A H =>
    feasible w ∧ P.acceptable w ∧ P.advance ν w ∧ P.covered μ w
  obtain ⟨u, begin⟩ := P.drop c
  obtain ⟨w, z, high⟩ := B.exists_max_image (fun k => ∑ i, P.u i (k i))
    ⟨u, mem_filter.mpr ⟨mem_univ _, begin⟩⟩
  obtain ⟨_, f, a, g, q⟩ := mem_filter.mp z
  obtain ⟨d, vd, v⟩ := c.2.1
  refine ⟨w, ⟨f, ⟨d, vd, lt_of_lt_of_le v (g d)⟩, ?_⟩, a⟩
  intro i b
  by_contra! l
  obtain ⟨x, fx, ax, gx, qx, j, e⟩ := P.repair f a q ⟨i, b, l⟩
  have m : x ∈ B := mem_filter.mpr ⟨mem_univ _, fx, ax,
    fun k => (g k).trans (gx k), qx⟩
  exact not_lt_of_ge (high x m) (sum_lt_sum (fun k _ => gx k) ⟨j, mem_univ _, e⟩)

theorem ir_iff [Fintype A] [Fintype H] (μ : Partial A H) :
    P.neutral μ ↔ ¬∃ ν, P.correction μ ν ∧ P.acceptable ν :=
  ⟨fun n ⟨ν, c, _⟩ => n ⟨ν, c⟩, fun n ⟨_, c⟩ => n (P.normalize c)⟩

#print axioms normalize
#print axioms ir_iff
end School
end Neutral
