import PartialMarket

/-! Balanced completion by private schools and dummy applicants.
Every rank is defined explicitly; ties are not introduced. -/
namespace Neutral.School
open scoped Classical
variable {A H : Type}

abbrev Full (A H : Type) := (A ⊕ H) ≃ (H ⊕ A)

def personal (ν : Partial A H) (i : A) : H ⊕ A :=
  match ν i with
  | none => .inr i
  | some h => .inl h

noncomputable def exchange (ν : Partial A H) : A ⊕ H → A ⊕ H
  | .inl i => match ν i with
    | none => .inl i
    | some h => .inr h
  | .inr h => if z : ∃ i, ν i = some h then .inl (Classical.choose z) else .inr h

variable {μ ν : Partial A H}

theorem twice (f : feasible ν) : Function.Involutive (exchange ν) := by
  intro a
  cases a with
  | inl i =>
    cases e : ν i with
    | none => simp [exchange, e]
    | some h =>
      have z : ∃ j, ν j = some h := ⟨i, e⟩
      rw [exchange, e]
      change exchange ν (.inr h) = _
      rw [exchange, dite_eq_left z, f (Classical.choose_spec z) e]
  | inr h =>
    by_cases z : ∃ i, ν i = some h
    · rw [exchange, dite_eq_left z, exchange, Classical.choose_spec z]
    · simp [exchange, z]

noncomputable def complete (f : feasible ν) : Full A H :=
  (Equiv.mk (exchange ν) (exchange ν) (twice f) (twice f)).trans (Equiv.sumComm _ _)

theorem real (f : feasible ν) (i : A) : complete f (.inl i) = personal ν i := by
  change Equiv.sumComm _ _ (exchange ν (.inl i)) = _
  rw [exchange, personal]
  cases ν i <;> rfl

def decode : H ⊕ A → Option H
  | .inl h => some h
  | .inr _ => none

def project (m : Full A H) : Partial A H := fun i => decode (m (.inl i))

theorem projected {m : Full A H} {i : A} {h : H} :
    project m i = some h ↔ m (.inl i) = .inl h := by
  unfold project
  cases m (.inl i) <;> simp [decode]

theorem feasible_project (m : Full A H) : feasible (project m) := by
  intro i j h u v
  exact Sum.inl.inj (m.injective ((projected.mp u).trans (projected.mp v).symm))

@[simp] theorem project_complete (f : feasible ν) : project (complete f) = ν := by
  funext i
  rw [project, real, personal]
  cases ν i <;> rfl

variable [Fintype A] [Fintype H] (P : School A H)

noncomputable def idx {V : Type} [Fintype V] (x : V) : ℕ := Fintype.equivFin V x

theorem idx_lt {V : Type} [Fintype V] (x : V) : idx x < Fintype.card V :=
  (Fintype.equivFin V x).isLt

theorem idx_inj {V : Type} [Fintype V] {x y : V} (e : idx x = idx y) : x = y :=
  (Fintype.equivFin V).injective (Fin.ext e)

noncomputable def realU (i : A) : H ⊕ A → ℕ
  | .inl h => Fintype.card A + P.u i (some h)
  | .inr j => if i = j then Fintype.card A + P.u i none else idx j

omit [Fintype H] in
theorem strict_realU (i : A) : Function.Injective (P.realU i) := by
  rintro (h|j) (k|l) z
  · rw [realU, realU] at z
    exact congrArg Sum.inl (Option.some.inj (P.strictU i (Nat.add_left_cancel z)))
  · rw [realU, realU] at z
    split at z
    · have u := P.strictU i (Nat.add_left_cancel z)
      contradiction
    · have := idx_lt l
      omega
  · rw [realU, realU] at z
    split at z
    · have u := P.strictU i (Nat.add_left_cancel z)
      contradiction
    · have := idx_lt j
      omega
  · have b := idx_lt j
    have c := idx_lt l
    rw [realU, realU] at z
    split at z <;> split at z
    · subst_vars; rfl
    · omega
    · omega
    · exact congrArg Sum.inr (idx_inj z)

noncomputable def fullU (b : Full A H) : A ⊕ H → H ⊕ A → ℕ
  | .inl i, s => P.realU i s
  | .inr k, s => if s = b (.inr k) then 0 else idx s + 1

theorem strict_fullU (b : Full A H) (i : A ⊕ H) : Function.Injective (P.fullU b i) := by
  cases i with
  | inl d => exact P.strict_realU d
  | inr k =>
    intro x y z
    rw [fullU, fullU] at z
    split at z <;> split at z
    · exact by subst_vars; rfl
    · omega
    · omega
    · exact idx_inj (Nat.succ.inj z)

noncomputable def realP (b : Full A H) (h : H) : A ⊕ H → ℕ
  | .inl i => Fintype.card H + 1 + P.p h i
  | .inr j => if b (.inr j) = .inl h then Fintype.card H else idx j

omit [Fintype A] in
theorem strict_realP (b : Full A H) (h : H) : Function.Injective (P.realP b h) := by
  rintro (i|j) (k|l) e
  · rw [realP, realP] at e
    exact congrArg Sum.inl (P.strictP h (Nat.add_left_cancel e))
  · have u := idx_lt l
    rw [realP, realP] at e
    split at e <;> omega
  · have u := idx_lt j
    rw [realP, realP] at e
    split at e <;> omega
  · have u := idx_lt j
    have v := idx_lt l
    rw [realP, realP] at e
    split at e <;> split at e
    · next a z => exact b.injective (a.trans z.symm)
    · omega
    · omega
    · exact congrArg Sum.inr (idx_inj e)

noncomputable def fullP (b : Full A H) : H ⊕ A → A ⊕ H → ℕ
  | .inl h, x => P.realP b h x
  | .inr i, x => if b x = .inr i then Fintype.card (A ⊕ H) else idx x

theorem strict_fullP (b : Full A H) (h : H ⊕ A) : Function.Injective (P.fullP b h) := by
  cases h with
  | inl k => exact P.strict_realP b k
  | inr i =>
    intro x y z
    have a := idx_lt x
    have c := idx_lt y
    rw [fullP, fullP] at z
    split at z <;> split at z
    · next u v => exact b.injective (u.trans v.symm)
    · omega
    · omega
    · exact idx_inj z

noncomputable def balanced (b : Full A H) : Market (A ⊕ H) (H ⊕ A) where
  u := P.fullU b
  p := P.fullP b
  strictU := P.strict_fullU b
  strictP := P.strict_fullP b

#print axioms twice
#print axioms strict_fullU
#print axioms strict_fullP
end Neutral.School
