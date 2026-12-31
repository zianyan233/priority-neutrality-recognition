import Region

/-! First unfinished occurrences at the cut below a strong component. -/
namespace Neutral.Trace
open scoped Classical
variable {A H : Type} {P : Market A H} (T : Trace P)
variable {a i d : A} {r : ℕ} {h : H} {x : Node A}

noncomputable abbrev seat (a : A) := T.atCut (T.below a)
def active (a i : A) := T.seat a i ≠ T.goal i
def pool (a i : A) := T.interior a (.inr i) ∨
  ∃ r, T.interior a (.inl r) ∧ T.moves r i

def pending (a i : A) (r : ℕ) := (.inl r : Node A) ∉ T.below a ∧ T.moves r i

noncomputable def first (a i : A) :=
  if h : ∃ r, T.pending a i r then Nat.find h else 0

theorem pending_active (p : T.pending a i r) : T.active a i := by
  have e := T.stopped (T.closed_below a) p.1 p.2 T.k (T.early p.2).le
  have b := T.earlier (T.closed_below a) i r
  have u := lt_of_le_of_lt b (T.strict p.2)
  have k := lt_of_lt_of_le u (T.cap _ i)
  intro same
  exact ne_of_lt k (congrArg (P.u i) (e.symm.trans same))

theorem has_pending (b : T.active a i) : ∃ r, T.pending a i r := by
  by_contra no
  exact b (T.all_prior (T.closed_below a) _ i (fun r _ m =>
    not_not.mp (fun out => no ⟨r, out, m⟩)))

theorem first_pending (b : T.active a i) : T.pending a i (T.first a i) := by
  rw [first, dite_eq_left (T.has_pending b)]
  exact Nat.find_spec (T.has_pending b)

theorem first_le (p : T.pending a i r) : T.first a i ≤ r := by
  have e : ∃ s, T.pending a i s := ⟨r, p⟩
  rw [first, dite_eq_left e]
  exact Nat.find_min' e p

theorem older (_b : T.active a i) {s : ℕ} (l : s < T.first a i)
    (m : T.moves s i) : (.inl s : Node A) ∈ T.below a :=
  not_not.mp (fun outside => not_lt_of_ge (T.first_le ⟨outside, m⟩) l)

theorem front_seat (b : T.active a i) :
    T.seat a i = T.m (T.first a i) i := by
  have p := T.first_pending b
  exact (T.stopped (T.closed_below a) p.1 p.2 _ (T.early p.2).le).trans
    (T.all_prior (T.closed_below a) _ i (fun _ => T.older b))

theorem front_inside (b : T.active a i) (s : T.pool a i) :
    T.interior a (.inl (T.first a i)) := by
  have p := T.first_pending b
  rcases s with t|⟨r, q, m⟩
  · exact T.inside_next t (Or.inl ⟨_, rfl, p.2⟩) p.1
  · rcases (T.first_le (a := a) ⟨T.outside q, m⟩).eq_or_lt with z|l
    · rwa [z]
    · exact T.inside_next q ⟨i, m, Or.inl ⟨_, rfl, l, p.2⟩⟩ p.1

theorem open_terminal (s : T.pool a i) : (.inr i : Node A) ∉ T.below a := by
  rcases s with t|⟨_, q, m⟩
  · exact T.outside t
  · exact fun b => T.outside q (T.closed_below a b (Or.inl ⟨_, rfl, m⟩))

theorem stationary (s : T.pool a i) (b : ¬T.active a i) :
    T.interior a (.inr i) := by
  rcases s with t|⟨_, q, m⟩
  · exact t
  · exact False.elim (b (T.pending_active ⟨T.outside q, m⟩))

theorem settled_seat (b : ¬T.active a i) : T.seat a i = T.goal i := not_not.mp b

theorem pool_hit (v : T.interior a x) (e : T.hit d h x) : T.pool a d := by
  cases x with
  | inl r => exact Or.inr ⟨r, v, T.hit_move e⟩
  | inr i => exact Or.inl (e.1 ▸ v)

theorem willing_inside (s : T.pool a i) (b : ¬T.active a i)
    (l : T.live (T.below a) (T.seat a i) d) : T.pool a d := by
  obtain ⟨x, e, h⟩ := T.live_hit (T.closed_below a) l
  rw [T.settled_seat b] at e
  exact T.pool_hit (T.inside_next (T.stationary s b) (Or.inr ⟨d, e⟩) h) e

theorem intended (s : T.pool a i) (b : T.active a i) :
    let r := T.first a i
    let d := T.take r i
    T.pool a d ∧ T.active a d ∧ T.live (T.below a) (T.seat a i) d ∧
    T.first a d ≤ r := by
  let r := T.first a i
  let d := T.take r i
  have u := T.front_inside b s
  have m := T.take_moves (T.first_pending b).2
  have q : T.pool a d := Or.inr ⟨r, u, m⟩
  have p : T.pending a d r := ⟨T.outside u, m⟩
  have B := T.pending_active p
  refine ⟨q, B, ⟨T.open_terminal q, ?_⟩, T.first_le p⟩
  have low := T.front_seat B
  have mid : P.u d (T.m (T.first a d) d) ≤ P.u d (T.m r d) :=
    T.mono d (T.first_le p)
  change P.u d (T.seat a d) < P.u d (T.seat a i)
  rw [low, T.front_seat b]
  exact lt_of_le_of_lt mid (by simpa only [take_eq] using T.strict m)

theorem better_inside (s : T.pool a i) (b : T.active a i)
    (l : T.live (T.below a) (T.seat a i) d)
    (g : P.p (T.seat a i) (T.take (T.first a i) i) < P.p (T.seat a i) d) :
    T.pool a d ∧ ((P.violated T.goal d ∧ P.u d (T.goal d) < P.u d (T.seat a i)) ∨
      (T.active a d ∧ T.first a d < T.first a i)) := by
  obtain ⟨x, e, h⟩ := T.live_hit (T.closed_below a) l
  rw [T.front_seat b] at e g ⊢
  have u := T.front_inside b s
  have m := (T.first_pending b).2
  have v : T.interior a x := T.inside_next u ⟨i, m, Or.inr ⟨d, e, g⟩⟩ h
  refine ⟨T.pool_hit v e, ?_⟩
  cases x with
  | inr j =>
    have p := T.floorP (T.first a i + 1) (T.m (T.first a i) i)
    exact Or.inl ⟨⟨_, e.2, lt_of_le_of_lt p g⟩, e.2⟩
  | inl r =>
    have p : T.pending a d r := ⟨h, T.hit_move e⟩
    refine Or.inr ⟨T.pending_active p, lt_of_le_of_lt (T.first_le p) ?_⟩
    by_contra! z
    have k := lt_of_le_of_lt (T.mono d z) e.1
    exact not_lt_of_ge (T.best _ _ m d k (e.2.trans (T.cap _ d))) g

#print axioms better_inside
end Neutral.Trace
