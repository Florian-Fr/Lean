module

public import TopComb.GrunbaumColoring.PolyhedralJoins

/-!
# Alternating orders at a vertex of degree four

* `TopComb.GrunbaumColoring.RotationSystem.AlternatesAt`: the edges at a vertex to the neighbours in
  a set and the other edges alternate in the cyclic order.
* `TopComb.GrunbaumColoring.exists_cyclicOrders`: cyclic orders at two vertices of degree four with
  two marked neighbours each can be rotated such that the marked neighbours are at the same
  positions, if the marked neighbours alternate with the others at both vertices or at neither.

## References

* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Section 2.
-/

@[expose] public section

namespace TopComb.GrunbaumColoring

universe u

variable {V W : Type u}

/-! ### Cyclic orders at a vertex of degree four -/

namespace RotationSystem

variable {G : SimpleGraph V}

/-- The edges from `z` to the neighbours in the set `A` **alternate** with the other edges at `z` in
the cyclic order. -/
def AlternatesAt (R : RotationSystem G) (z : V) (A : Set V) : Prop :=
  ∀ d : G.Dart, d.fst = z → (d.snd ∈ A ↔ (R.next d).snd ∉ A)

/-- The neighbours of a vertex of degree four in cyclic order. -/
theorem exists_isCyclicOrderAt [Finite V] (R : RotationSystem G) {z : V}
    (hz : (G.neighborSet z).ncard = 4) : ∃ x : Fin 4 → V, R.IsCyclicOrderAt z x := by
  obtain ⟨w, hw⟩ : (G.neighborSet z).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hz]; decide)
  let d₀ : G.Dart := ⟨(z, w), hw⟩
  have hfst : ∀ n, ((R.next ^ n) d₀).fst = z := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, R.fst_next, ih]
  -- the darts at `z` are the powers of `next`
  have hper : d₀ ∈ Function.periodicPts R.next :=
    Function.mk_mem_periodicPts (orderOf_pos R.next) (by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow,
        pow_orderOf_eq_one]
      rfl)
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hfix := Function.isPeriodicPt_minimalPeriod R.next d₀
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := R.next) (x := d₀)
  generalize Function.minimalPeriod R.next d₀ = N at hpos hfix hinj
  have hext : ∀ {d d' : G.Dart}, d.fst = z → d'.fst = z → d.snd = d'.snd → d = d' :=
    fun h1 h2 h3 => SimpleGraph.Dart.ext _ _ (Prod.ext (h1.trans h2.symm) h3)
  have himg : (fun n => (R.next^[n] d₀).snd) '' Set.Iio N = G.neighborSet z := by
    ext v
    constructor
    · rintro ⟨n, -, rfl⟩
      beta_reduce
      rw [SimpleGraph.mem_neighborSet, Equiv.Perm.iterate_eq_pow, ← hfst n]
      exact ((R.next ^ n) d₀).adj
    · intro hv
      obtain ⟨n, hn⟩ := (R.sameCycle d₀ ⟨(z, v), hv⟩ rfl).exists_nat_pow_eq
      refine ⟨n % N, Nat.mod_lt _ hpos, ?_⟩
      beta_reduce
      rw [hfix.iterate_mod_apply, Equiv.Perm.iterate_eq_pow, hn]
  have hinj' : Set.InjOn (fun n => (R.next^[n] d₀).snd) (Set.Iio N) := by
    intro n hn m hm h1
    refine hinj hn hm (hext ?_ ?_ h1)
    · beta_reduce
      rw [Equiv.Perm.iterate_eq_pow, hfst]
    · beta_reduce
      rw [Equiv.Perm.iterate_eq_pow, hfst]
  obtain rfl : N = 4 := by
    rw [← hz, ← himg, hinj'.ncard_image, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  refine ⟨fun k => (R.next^[k.val] d₀).snd, fun k l h1 => Fin.ext (hinj' k.2 l.2 h1), fun v => ?_,
    fun d k hd hk => ?_⟩
  · rw [← SimpleGraph.mem_neighborSet, ← himg]
    exact ⟨fun ⟨n, hn, h1⟩ => ⟨⟨n, hn⟩, h1⟩, fun ⟨k, h1⟩ => ⟨k.val, k.2, h1⟩⟩
  · obtain rfl : d = R.next^[k.val] d₀ :=
      hext hd (by rw [Equiv.Perm.iterate_eq_pow, hfst]) hk
    have h1 : (k + 1).val = (k.val + 1) % 4 := Fin.val_add k 1
    rw [h1, hfix.iterate_mod_apply, Function.iterate_succ_apply']

theorem IsCyclicOrderAt.shift {R : RotationSystem G} {z : V} {x : Fin 4 → V}
    (h : R.IsCyclicOrderAt z x) (m : Fin 4) : R.IsCyclicOrderAt z fun k => x (m + k) where
  injective _ _ h1 := add_left_cancel (h.injective h1)
  adj_iff w := by
    rw [h.adj_iff]
    exact ⟨fun ⟨k, hk⟩ => ⟨k - m, by rw [add_sub_cancel, hk]⟩, fun ⟨k, hk⟩ => ⟨_, hk⟩⟩
  next d k hd hk := by rw [h.next d _ hd hk, add_assoc]

theorem IsCyclicOrderAt.alternatesAt_iff {R : RotationSystem G} {z : V} {x : Fin 4 → V}
    (h : R.IsCyclicOrderAt z x) (A : Set V) :
    R.AlternatesAt z A ↔ ∀ k, (x k ∈ A ↔ x (k + 1) ∉ A) := by
  constructor
  · intro h1 k
    have h2 : G.Adj z (x k) := (h.adj_iff _).2 ⟨k, rfl⟩
    have h3 := h1 ⟨(z, x k), h2⟩ rfl
    rwa [h.next ⟨(z, x k), h2⟩ k rfl rfl] at h3
  · intro h1 d hd
    have h2 : G.Adj z d.snd := by rw [← hd]; exact d.adj
    obtain ⟨k, hk⟩ := (h.adj_iff _).1 h2
    rw [h.next d k hd hk.symm, ← hk]
    exact h1 k

end RotationSystem

/-- Two ways to choose two of four points on a circle agree after a rotation if the chosen points
alternate with the others in both cases or in neither case. -/
theorem exists_rotation_eq : ∀ f f' : Fin 4 → Bool, (Finset.univ.filter fun k => f k).card = 2 →
    (Finset.univ.filter fun k => f' k).card = 2 →
      ((∀ k, f k = !f (k + 1)) ↔ ∀ k, f' k = !f' (k + 1)) → ∃ m, ∀ k, f (m + k) = f' k := by
  decide

/-- Cyclic orders of the neighbours of two vertices of degree four, with two marked neighbours each,
can be rotated such that the marked neighbours are at the same positions, if the marked neighbours
alternate with the others at both vertices or at neither. -/
theorem exists_cyclicOrders [Finite V] [Finite W] {K : SimpleGraph V} {L : SimpleGraph W}
    {R : RotationSystem K} {S : RotationSystem L} {z : V} {z' : W} {A : Set V} {B : Set W}
    (hz : (K.neighborSet z).ncard = 4) (hz' : (L.neighborSet z').ncard = 4)
    (hA : (K.neighborSet z ∩ A).ncard = 2) (hB : (L.neighborSet z' ∩ B).ncard = 2)
    (h : R.AlternatesAt z A ↔ S.AlternatesAt z' B) :
    ∃ (x : Fin 4 → V) (a : Fin 4 → W), R.IsCyclicOrderAt z x ∧ S.IsCyclicOrderAt z' a ∧
      ∀ k, x k ∈ A ↔ a k ∈ B := by
  classical
  obtain ⟨x, hx⟩ := R.exists_isCyclicOrderAt hz
  obtain ⟨a, ha⟩ := S.exists_isCyclicOrderAt hz'
  have key : ∀ {V : Type u} {G : SimpleGraph V} {Q : RotationSystem G} {t : V} {y : Fin 4 → V}
      (A : Set V), Q.IsCyclicOrderAt t y → (G.neighborSet t ∩ A).ncard = 2 →
        (Finset.univ.filter fun k => decide (y k ∈ A) = true).card = 2 := by
    intro V G Q t y A hy hA
    rw [← hA, ← Set.ncard_coe_finset, ← hy.injective.injOn.ncard_image]
    congr 1
    ext w
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(hy.adj_iff _).2 ⟨k, rfl⟩, by simpa using hk⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨k, rfl⟩ := (hy.adj_iff _).1 h1
      exact ⟨k, by simpa using h2, rfl⟩
  have halt : ∀ P Q : Prop, (decide P = !decide Q) ↔ (P ↔ ¬ Q) := fun P Q => by
    by_cases P <;> by_cases Q <;> simp_all
  rw [hx.alternatesAt_iff, ha.alternatesAt_iff] at h
  obtain ⟨m, hm⟩ := exists_rotation_eq (fun k => decide (x k ∈ A)) (fun k => decide (a k ∈ B))
    (key A hx hA) (key B ha hB) (by simpa only [halt] using h)
  exact ⟨_, a, hx.shift m, ha, fun k => decide_eq_decide.1 (hm k)⟩

/-- Two enumerations of the neighbours of two vertices define a bijection between the neighbours. -/
theorem exists_bijection {K : SimpleGraph V} {L : SimpleGraph W} {R : RotationSystem K}
    {S : RotationSystem L} {z : V} {z' : W} {x : Fin 4 → V} {a : Fin 4 → W}
    (hx : R.IsCyclicOrderAt z x) (ha : S.IsCyclicOrderAt z' a) : ∃ (p : V → W) (q : W → V),
      (∀ w, K.Adj z w → L.Adj z' (p w) ∧ q (p w) = w) ∧
      (∀ w, L.Adj z' w → K.Adj z (q w) ∧ p (q w) = w) ∧ ∀ k, p (x k) = a k := by
  classical
  have hp : ∀ k, Function.extend x a (fun _ => z') (x k) = a k := hx.injective.extend_apply _ _
  have hq : ∀ k, Function.extend a x (fun _ => z) (a k) = x k := ha.injective.extend_apply _ _
  refine ⟨Function.extend x a fun _ => z', Function.extend a x fun _ => z, fun w hw => ?_,
    fun w hw => ?_, hp⟩
  · obtain ⟨k, rfl⟩ := (hx.adj_iff w).1 hw
    rw [hp, hq]
    exact ⟨(ha.adj_iff _).2 ⟨k, rfl⟩, rfl⟩
  · obtain ⟨k, rfl⟩ := (ha.adj_iff w).1 hw
    rw [hq, hp]
    exact ⟨(hx.adj_iff _).2 ⟨k, rfl⟩, rfl⟩

end TopComb.GrunbaumColoring
