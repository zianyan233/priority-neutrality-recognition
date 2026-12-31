import Front

/-! Choosing recipients on a component and the strict descent argument. -/
namespace Neutral.Trace
open Finset Relation
open scoped Classical
variable {A H : Type} {P : Market A H} (T : Trace P)
variable {a i d : A}

/-- Giving the seat of i at the cut to d corrects a violation. -/
def win (a i d : A) :=
  P.violated T.goal d ∧ P.u d (T.goal d) < P.u d (T.seat a i)

structure Choice (a i d : A) : Prop where
  pool : T.pool a d
  wants : T.live (T.below a) (T.seat a i) d
  safe : ∀ j, T.active a j → P.u j (T.seat a j) < P.u j (T.seat a i) →
    P.p (T.seat a i) j ≤ P.p (T.seat a i) d
  greedy : T.active a i → ∀ j, T.live (T.below a) (T.seat a i) j →
    P.p (T.seat a i) j ≤ P.p (T.seat a i) d
  route : ¬ T.active a i → ¬ T.active a d → d = a ∨ T.dist a d < T.dist a i

theorem active_live (b : T.active a d)
    (h : P.u d (T.seat a d) < P.u d (T.seat a i)) :
    T.live (T.below a) (T.seat a i) d :=
  ⟨fun u => b (T.settled (T.closed_below a) u), h⟩

theorem stationary_arc (s : T.pool a i) (b : ¬T.active a i)
    (none : ¬∃ j, T.active a j ∧ P.u j (T.seat a j) < P.u j (T.seat a i)) :
    ∃ d, T.Choice a i d := by
  have u := T.stationary s b
  obtain ⟨x, arc, v, z⟩ := T.next_interior u
  have out := T.outside v
  rcases arc with ⟨r, rfl, m⟩|⟨j, h⟩
  · exact False.elim (b (T.pending_active ⟨out, m⟩))
  · have g := T.hit_live (T.closed_below a) h out
    rw [← T.settled_seat b] at g
    refine ⟨j, T.pool_hit v h, g, fun k l p => False.elim (none ⟨k,l,p⟩),
      fun l => False.elim (b l), ?_⟩
    intro _ nj
    cases x with
    | inl r => exact False.elim (nj (T.pending_active ⟨out, T.hit_move h⟩))
    | inr d =>
      obtain ⟨rfl, _⟩ := h
      exact z.imp_left Sum.inr.inj

theorem choice_exists [Fintype A] (s : T.pool a i) : ∃ d, T.Choice a i d := by
  by_cases b : T.active a i
  · let L := univ.filter (T.live (T.below a) (T.seat a i))
    obtain ⟨q, _, g, _⟩ := T.intended s b
    obtain ⟨d, hd, max⟩ := L.exists_max_image (P.p (T.seat a i))
      ⟨_, mem_filter.mpr ⟨mem_univ _, g⟩⟩
    have l := (mem_filter.mp hd).2
    have high : ∀ j, T.live (T.below a) (T.seat a i) j →
        P.p (T.seat a i) j ≤ P.p (T.seat a i) d :=
      fun j jg => max j (mem_filter.mpr ⟨mem_univ _, jg⟩)
    refine ⟨d, ?_, l, fun j u e => high j (T.active_live u e), fun _ => high,
      fun n => False.elim (n b)⟩
    rcases (high _ g).eq_or_lt with e|e
    · exact P.strictP _ e ▸ q
    · exact (T.better_inside s b l e).1
  · by_cases w : ∃ j, T.active a j ∧ P.u j (T.seat a j) < P.u j (T.seat a i)
    · obtain ⟨j, z⟩ := w
      let L := univ.filter (fun j => T.active a j ∧
        P.u j (T.seat a j) < P.u j (T.seat a i))
      obtain ⟨d, hd, max⟩ := L.exists_max_image (P.p (T.seat a i))
        ⟨j, mem_filter.mpr ⟨mem_univ _, z⟩⟩
      obtain ⟨_, u, e⟩ := mem_filter.mp hd
      have l := T.active_live u e
      exact ⟨d, T.willing_inside s b l, l, fun k jg r =>
        max k (mem_filter.mpr ⟨mem_univ _, jg, r⟩),
        fun p => False.elim (b p), fun _ nd => False.elim (nd u)⟩
    · exact T.stationary_arc s b w

theorem descends (s : T.pool a i) (b : T.active a i) (q : T.Choice a i d)
    (n : ¬T.win a i d) : T.active a d ∧ T.first a d ≤ T.first a i ∧
      (T.first a d = T.first a i → d = T.take (T.first a i) i) := by
  obtain ⟨_, u, g, le⟩ := T.intended s b
  rcases (q.greedy b _ g).eq_or_lt with e|e
  · have eq := P.strictP _ e
    subst d
    exact ⟨u, le, fun _ => rfl⟩
  · obtain ⟨v, k⟩ := (T.better_inside s b q.wants e).2.resolve_left n
    exact ⟨v, k.le, fun h => False.elim (ne_of_lt k h)⟩

/-- An entire exposed rotation cannot remain in the component if every
seat takes its intended winner. -/
theorem escape {r : ℕ} (inside : T.interior a (.inl r))
    (all : ∀ i, T.moves r i →
      T.active a i ∧ T.first a i = r ∧ T.Choice a i (T.take r i)) : False := by
  obtain ⟨x, e, v, _⟩ := T.next_interior inside
  obtain ⟨j, m, e⟩ := e
  obtain ⟨b, z, q⟩ := all j m
  have out := T.outside v
  rcases e with ⟨s, rfl, l, p⟩|⟨d, h, g⟩
  · exact out (T.older b (by rwa [z]) p)
  · have w := T.hit_live (T.closed_below a) h out
    have eq : T.seat a j = T.m r j := (T.front_seat b).trans (by rw [z])
    rw [← eq] at w g
    exact not_lt_of_ge (q.greedy b d w) g

theorem closed_win [Fintype A] (mark : P.violated T.goal a)
    (S : Set A) (ne : S.Nonempty) (sub : ∀ i ∈ S, T.pool a i)
    (f : A → A) (inside : ∀ i ∈ S, f i ∈ S) (pick : ∀ i ∈ S, T.Choice a i (f i)) :
    ∃ i ∈ S, T.win a i (f i) := by
  by_contra no
  have miss : ∀ i ∈ S, ¬T.win a i (f i) := fun i si w => no ⟨i, si, w⟩
  by_cases active : ∃ i ∈ S, T.active a i
  · obtain ⟨j, sj, aj⟩ := active
    let D := univ.filter (fun i => i ∈ S ∧ T.active a i)
    obtain ⟨k, hk, min⟩ := D.exists_min_image (T.first a)
      ⟨j, mem_filter.mpr ⟨mem_univ _, sj, aj⟩⟩
    obtain ⟨_, sk, ak⟩ := mem_filter.mp hk
    let r := T.first a k
    let B := {i | i ∈ S ∧ T.active a i ∧ T.first a i = r}
    have fixed : ∀ i ∈ B, f i = T.take r i ∧ f i ∈ B := by
      rintro i ⟨si, b, e⟩
      obtain ⟨u, le, eq⟩ := T.descends (sub i si) b (pick i si) (miss i si)
      have z := min (f i) (mem_filter.mpr ⟨mem_univ _, inside i si, u⟩)
      have h : T.first a (f i) = T.first a i := le_antisymm le (by rw [e]; exact z)
      exact ⟨(eq h).trans (by rw [e]), inside i si, u, h.trans e⟩
    have all : ∀ i, T.moves r i → i ∈ B := by
      apply T.ring r B ⟨k, sk, ak, rfl⟩
      intro i bi
      obtain ⟨g, inB⟩ := fixed i bi
      obtain ⟨_, b, e⟩ := bi
      exact ⟨by rw [← e]; exact (T.first_pending b).2, g ▸ inB⟩
    apply T.escape (T.front_inside ak (sub k sk))
    intro i m
    have z := all i m
    exact ⟨z.2.1, z.2.2, (fixed i z).1 ▸ pick i z.1⟩
  · obtain ⟨j, sj⟩ := ne
    obtain ⟨k, hk, min⟩ := (univ.filter (· ∈ S)).exists_min_image (T.dist a)
      ⟨j, mem_filter.mpr ⟨mem_univ _, sj⟩⟩
    have sk := (mem_filter.mp hk).2
    have n : ∀ i ∈ S, ¬T.active a i := fun i si b => active ⟨i, si, b⟩
    have sf := inside k sk
    have q := pick k sk
    have z := min (f k) (mem_filter.mpr ⟨mem_univ _, sf⟩)
    have e := (q.route (n k sk) (n _ sf)).resolve_right (not_lt_of_ge z)
    apply miss k sk
    have u := q.wants.2
    change P.u (f k) (T.seat a (f k)) < _ at u
    rw [T.settled_seat (n _ sf)] at u
    exact ⟨e.symm ▸ mark, u⟩

#print axioms choice_exists
#print axioms closed_win
end Neutral.Trace
