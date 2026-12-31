import Criterion

/-! Reachability compression: keep adjacent history links and only those
priority comparisons newly exposed when a school changes hands. -/
namespace Neutral.Trace
open Finset Relation
open scoped Classical
variable {A H : Type} {P : Market A H} (T : Trace P)
variable {r s : ℕ} {i d : A} {x y : Node A} {h : H}

def prev (i : A) (s r : ℕ) : Prop :=
  s < r ∧ T.moves s i ∧ ∀ u < r, T.moves u i → u ≤ s

def sparse : Node A → Node A → Prop
  | .inl r, x => ∃ i, T.moves r i ∧
    ((∃ s, x = .inl s ∧ T.prev i s r) ∨
      ∃ d, T.hit d (T.m r i) x ∧
        P.p (T.m r i) (T.take r i) < P.p (T.m r i) d ∧
        P.p (T.m r i) d ≤ P.p (T.m r i) i)
  | .inr i, x => (∃ s, x = .inl s ∧ T.prev i s T.k) ∨
    ∃ d, T.hit d (T.goal i) x

theorem subedge (b : T.sparse x y) : T.edge x y := by
  cases x with
  | inl r =>
    obtain ⟨i, m, ⟨s, e, l, a, _⟩|⟨j, h, z, _⟩⟩ := b
    · exact ⟨i, m, Or.inl ⟨s, e, l, a⟩⟩
    · exact ⟨i, m, Or.inr ⟨j, h, z⟩⟩
  | inr i =>
    rcases b with ⟨s, e, _, a, _⟩|w
    · exact Or.inl ⟨s, e, a⟩
    · exact Or.inr w

theorem exists_prev (z : ∃ s < r, T.moves s i) : ∃ s, T.prev i s r := by
  obtain ⟨s, b, m⟩ := z
  let D := (range r).filter fun t => T.moves t i
  have h : D.Nonempty := ⟨s, mem_filter.mpr ⟨mem_range.mpr b, m⟩⟩
  obtain ⟨a, u⟩ := mem_filter.mp (max'_mem D h)
  exact ⟨_, mem_range.mp a, u, fun t l w => le_max' D t
    (mem_filter.mpr ⟨mem_range.mpr l, w⟩)⟩

theorem stationary_interval (l : s ≤ r)
    (n : ∀ t, s ≤ t → t < r → ¬ T.moves t i) : T.m s i = T.m r i := by
  induction r, l using Nat.le_induction with
  | base => rfl
  | succ r b ih =>
    exact (ih (fun t z e => n t z (Nat.lt_succ_of_lt e))).trans
      (not_not.mp (n r b (Nat.lt_succ_self _)))

theorem chain_link (m : T.moves r i) (l : s < r) (p : T.moves s i) :
    TransGen T.sparse (.inl r) (.inl s) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    obtain ⟨u, b⟩ := T.exists_prev (i := i) (r := r) ⟨s, l, p⟩
    have w : T.sparse (.inl r) (.inl u) := ⟨i, m, Or.inl ⟨u, rfl, b⟩⟩
    rcases (b.2.2 s l p).eq_or_lt with e|e
    · rw [e]; exact .single w
    · exact (TransGen.single w).trans (ih u b.1 b.2.1 e)

theorem threshold (g : T.hit d h x) : P.u d (T.m 0 d) < P.u d h := by
  cases x with
  | inl r => exact lt_of_le_of_lt (T.mono d (Nat.zero_le _)) g.1
  | inr j => exact lt_of_le_of_lt (T.mono d (Nat.zero_le T.k)) g.2

theorem compare_path (m : T.moves r i) (e : T.hit d (T.m r i) x)
    (g : P.p (T.m r i) (T.take r i) < P.p (T.m r i) d) :
    TransGen T.sparse (.inl r) x := by
  induction r using Nat.strong_induction_on generalizing i with
  | ind r ih =>
    by_cases le : P.p (T.m r i) d ≤ P.p (T.m r i) i
    · exact .single ⟨i, m, Or.inr ⟨d, e, g, le⟩⟩
    have high := lt_of_not_ge le
    have exists_old : ∃ s < r, T.moves s i := by
      by_contra no
      have b : T.m 0 i = T.m r i := T.stationary_interval (Nat.zero_le r)
        (fun s _ l p => no ⟨s, l, p⟩)
      apply T.start d
      refine ⟨_, T.threshold e, ?_⟩
      rwa [← b, Equiv.symm_apply_apply, b]
    obtain ⟨s, p⟩ := T.exists_prev exists_old
    have b : T.m (s+1) i = T.m r i := T.stationary_interval p.1
      (fun u z l v => not_lt_of_ge (p.2.2 u l v) z)
    have a := T.chain_link m p.1 p.2.1
    have eq : T.m s ((T.take s).symm i) = T.m r i :=
      (T.inverse_seat s i).trans b
    apply a.trans
    apply ih s p.1 (T.inverse_moves p.2.1)
    · rwa [eq]
    · rwa [eq, Equiv.apply_symm_apply]

theorem expand (e : T.edge x y) : TransGen T.sparse x y := by
  cases x with
  | inl r =>
    rcases e with ⟨i, m, ⟨s, rfl, l, b⟩|⟨d, h, g⟩⟩
    · exact T.chain_link m l b
    · exact T.compare_path m h g
  | inr i =>
    rcases e with ⟨s, rfl, m⟩|h
    · obtain ⟨r, b⟩ := T.exists_prev (r := T.k) (i := i) ⟨s, T.early m, m⟩
      have v : T.sparse (.inr i) (.inl r) := Or.inl ⟨_, rfl, b⟩
      rcases (b.2.2 s (T.early m) m).eq_or_lt with z|z
      · rw [z]; exact .single v
      · exact (TransGen.single v).trans (T.chain_link b.2.1 z m)
    · exact .single (Or.inr h)

theorem paths : TransGen T.edge x y ↔ TransGen T.sparse x y := by
  constructor
  · intro p
    induction p with
    | single e => exact T.expand e
    | tail _ e ih => exact ih.trans (T.expand e)
  · intro p
    induction p with
    | single e => exact .single (T.subedge e)
    | tail _ e ih => exact ih.tail (T.subedge e)

theorem sparse_criterion [Fintype A] :
    P.neutral T.goal ↔ ¬ ∃ d, P.violated T.goal d ∧ TransGen T.sparse (.inr d) (.inr d) := by
  rw [T.criterion]
  simp only [flagged, T.paths]

#print axioms expand
#print axioms paths
#print axioms sparse_criterion
end Neutral.Trace
