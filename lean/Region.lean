import Cut

/-! A marked strong component and its strict successors. Distances serve
only to choose outgoing arcs on the stationary part of a component. -/
namespace Neutral
open Relation
open scoped Classical
variable {V : Type}

inductive Positive (R : V → V → Prop) (b : V) : V → ℕ → Prop where
  | one {x} : R x b → Positive R b x 1
  | more {x y n} : R x y → Positive R b y n → Positive R b x (n+1)

namespace Positive
variable {R : V → V → Prop} {x b : V}

theorem path {n : ℕ} (p : Positive R b x n) : TransGen R x b := by
  induction p with
  | one e => exact .single e
  | more e _ ih => exact (TransGen.single e).trans ih

theorem along (p : TransGen R x b) : ∃ n, Positive R b x n := by
  induction p with
  | single e => exact ⟨1, .one e⟩
  | tail first e ih =>
    obtain ⟨n, q⟩ := ih
    clear first
    induction q with
    | one f => exact ⟨2, .more f (.one e)⟩
    | more f _ ih =>
      obtain ⟨n, a⟩ := ih
      exact ⟨n+1, .more f a⟩

noncomputable def length (R : V → V → Prop) (b x : V) : ℕ :=
  if p : TransGen R x b then Nat.find (along p) else 0

theorem shorter (p : TransGen R x b) :
    ∃ y, R x y ∧ (y = b ∨ (TransGen R y b ∧ length R b y < length R b x)) := by
  have q : Positive R b x (length R b x) := by
    rw [length, dite_eq_left p]
    exact Nat.find_spec (along p)
  generalize z : length R b x = n at q
  cases q with
  | one e => exact ⟨_, e, Or.inl rfl⟩
  | more e a =>
    refine ⟨_, e, Or.inr ⟨a.path, ?_⟩⟩
    rw [length, dite_eq_left a.path]
    exact Nat.lt_succ_of_le (Nat.find_min' (along a.path) a)

end Positive

namespace Trace
variable {A H : Type} {P : Market A H} (T : Trace P)

def interior (a : A) (x : Node A) :=
  TransGen T.edge (.inr a) x ∧ TransGen T.edge x (.inr a)

def below (a : A) : Set (Node A) :=
  {x | TransGen T.edge (.inr a) x ∧ ¬ TransGen T.edge x (.inr a)}

theorem closed_below (a : A) : T.closed (T.below a) :=
  fun _ _ h e => ⟨h.1.tail e, fun u => h.2 ((TransGen.single e).trans u)⟩

theorem outside {a : A} {x : Node A} (m : T.interior a x) : x ∉ T.below a :=
  fun h => h.2 m.2

theorem inside_next {a : A} {x y : Node A} (m : T.interior a x) (e : T.edge x y)
    (h : y ∉ T.below a) : T.interior a y :=
  ⟨m.1.tail e, not_not.mp (fun b => h ⟨m.1.tail e, b⟩)⟩

noncomputable def dist (a i : A) := Positive.length T.edge (.inr a) (.inr i)

theorem next_interior {a : A} {x : Node A} (m : T.interior a x) :
    ∃ y, T.edge x y ∧ T.interior a y ∧ (y = .inr a ∨
      Positive.length T.edge (.inr a) y < Positive.length T.edge (.inr a) x) := by
  obtain ⟨y, e, h|⟨r, s⟩⟩ := Positive.shorter m.2
  · subst y
    have z := m.1.tail e
    exact ⟨_, e, ⟨z, z⟩, Or.inl rfl⟩
  · exact ⟨y, e, ⟨m.1.tail e, r⟩, Or.inr s⟩
#print axioms next_interior

end Trace
end Neutral
