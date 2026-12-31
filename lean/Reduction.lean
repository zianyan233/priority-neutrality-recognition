import Completion

/-! Projection and lifting. The resulting characterization is over the
actual partial-input school-choice model, not an assumed perfect market. -/
namespace Neutral.School
open Relation
open scoped Classical
variable {A H : Type} [Fintype A] [Fintype H] (P : School A H)
variable {μ ν : Partial A H} {b m : Full A H} {i : A} {h : H}

theorem exact_score (b : Full A H) (f : feasible μ) (i : A) :
    (P.balanced b).u (.inl i) (complete f (.inl i)) = Fintype.card A + P.u i (μ i) := by
  rw [real, personal]
  cases μ i <;> simp [balanced, fullU, realU]

theorem projection_score (b m : Full A H) (i : A) :
    (P.balanced b).u (.inl i) (m (.inl i)) ≤ Fintype.card A + P.u i (project m i) := by
  unfold project
  cases m (.inl i) with
  | inl h => exact le_rfl
  | inr j =>
    change P.realU i (.inr j) ≤ Fintype.card A + P.u i none
    rw [realU]
    have z := idx_lt j
    split <;> omega

theorem real_priority (b m : Full A H) (i : A) (h : H) :
    (P.balanced b).p (.inl h) (m.symm (.inl h)) < (P.balanced b).p (.inl h) (.inl i) ↔
      ∀ j, project m j = some h → P.p h j < P.p h i := by
  change P.realP b h _ < P.realP b h (.inl i) ↔ _
  cases e : m.symm (.inl h) with
  | inl j =>
    have z : project m j = some h := projected.mpr (by
      rw [← e, Equiv.apply_symm_apply])
    rw [realP, realP, Nat.add_lt_add_iff_left]
    exact ⟨fun a k u => by rwa [feasible_project m u z], fun a => a j z⟩
  | inr k =>
    constructor
    · intro _ j v
      have o := projected.mp v
      rw [← o, Equiv.symm_apply_apply] at e
      contradiction
    · intro _
      rw [realP, realP]
      have z := idx_lt k
      split <;> omega

theorem project_block (b m : Full A H) (v : P.violated (project m) i) :
    (P.balanced b).violated m (.inl i) := by
  obtain ⟨h, u, p⟩ := v
  exact ⟨.inl h, lt_of_le_of_lt (P.projection_score b m i)
    (Nat.add_lt_add_left u _), (P.real_priority b m i h).mpr p⟩

theorem private_first (b : Full A H) (i : A) (x : A ⊕ H) :
    (P.balanced b).p (.inr i) x ≤ (P.balanced b).p (.inr i) (b.symm (.inr i)) := by
  change P.fullP b (.inr i) x ≤ P.fullP b (.inr i) _
  rw [fullP, fullP, Equiv.apply_symm_apply, ite_eq_left rfl]
  have z := idx_lt x
  split <;> omega

theorem no_dummy (b : Full A H) (d : H) : ¬ (P.balanced b).violated b (.inr d) := by
  rintro ⟨(h|i), _, p⟩
  · change P.realP b h (b.symm (.inl h)) < P.realP b h (.inr d) at p
    have z := idx_lt d
    cases e : b.symm (.inl h) with
    | inl i =>
      rw [e, realP, realP] at p
      split at p <;> omega
    | inr k =>
      have u : b (.inr k) = .inl h := by rw [← e, Equiv.apply_symm_apply]
      rw [e, realP, realP, ite_eq_left u] at p
      split at p <;> omega
  · exact not_lt_of_ge (P.private_first b i _) p

theorem complete_block (f : feasible ν) (alt : b = complete f ∨ P.acceptable ν)
    (v : (P.balanced b).violated (complete f) (.inl i)) : P.violated ν i := by
  obtain ⟨(h|j), u, p⟩ := v
  · rw [P.exact_score b f] at u
    have z := (P.real_priority b (complete f) i h).mp p
    rw [project_complete] at z
    refine ⟨h, ?_, z⟩
    exact Nat.lt_of_add_lt_add_left u
  · rcases alt with rfl|a
    · exact False.elim (not_lt_of_ge (P.private_first _ _ _) p)
    · rw [P.exact_score b f] at u
      change _ < P.realU i (.inr j) at u
      rw [realU] at u
      have z := idx_lt j
      have e := a i
      split at u <;> omega

theorem project_correction (f : feasible μ)
    (c : (P.balanced (complete f)).correction (complete f) m) :
    P.correction μ (project m) := by
  obtain ⟨⟨(i|k), v, w⟩, p⟩ := c
  · refine ⟨feasible_project m, ⟨i, P.complete_block f (Or.inl rfl) v, ?_⟩, ?_⟩
    · rw [P.exact_score _ f] at w
      exact Nat.lt_of_add_lt_add_left (lt_of_lt_of_le w (P.projection_score _ m i))
    · intro j q
      have z := p (.inl j) (P.project_block _ _ q)
      rw [P.exact_score _ f] at z
      exact Nat.le_of_add_le_add_left (z.trans (P.projection_score _ m j))
  · exact False.elim (P.no_dummy _ k v)

theorem lift_correction (f : feasible μ) (c : P.correction μ ν) (a : P.acceptable ν) :
    (P.balanced (complete f)).correction (complete f) (complete c.1) := by
  obtain ⟨i, v, g⟩ := c.2.1
  constructor
  · have block : P.violated (project (complete f)) i := by rwa [project_complete]
    refine ⟨.inl i, P.project_block _ _ block, ?_⟩
    rw [P.exact_score, P.exact_score]
    exact Nat.add_lt_add_left g _
  · rintro (j|k) b
    · have w := P.complete_block c.1 (Or.inr a) b
      rw [P.exact_score, P.exact_score]
      exact Nat.add_le_add_left (c.2.2 _ w) _
    · change P.fullU (complete f) (.inr k) (complete f (.inr k)) ≤ _
      rw [fullU, ite_eq_left rfl]
      exact Nat.zero_le _

theorem reduction (f : feasible μ) :
    P.neutral μ ↔ (P.balanced (complete f)).neutral (complete f) := by
  constructor
  · rintro n ⟨_, c⟩
    exact n ⟨_, P.project_correction f c⟩
  · rintro n ⟨_, c⟩
    obtain ⟨_, q, a⟩ := P.normalize c
    exact n ⟨_, P.lift_correction f q a⟩

/-- General recognition, for finite possibly unequal sides and partial lists.
The alternative may be required to be acceptable by ir_iff. -/
theorem recognition (f : feasible μ) :
    P.neutral μ ↔ ∃ T : Trace (P.balanced (complete f)), T.goal = complete f ∧
      ¬∃ d, (P.balanced (complete f)).violated (complete f) d ∧
        TransGen T.sparse (.inr d) (.inr d) := by
  rw [P.reduction f, Market.recognition]

#print axioms project_correction
#print axioms lift_correction
#print axioms reduction
#print axioms recognition
end Neutral.School
