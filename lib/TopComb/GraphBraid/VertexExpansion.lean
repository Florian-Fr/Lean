module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TopComb.GraphBraid.OrderHomology

/-!
# Exact sequences for the expansion of a vertex

Let `X` and `Y` be posets and let `e_h : Y → X` be monotone maps for the elements `h` of a finite
set `H`. A poset `P` is a *vertex expansion* of these data (`TopComb.IsVertexExpansion`) if it is
the disjoint union of `X`, of `Y` and of `H × Y`, where `(h, y)` is above the elements `x ≤ e_h(y)`
of `X`, the elements `y' ≤ y` of `Y` and the elements `(h, y')` with `y' ≤ y`. The realization of
`P` is the union of the realizations of `X` and `Y` and of cylinders over the realization of `Y`,
one for each `h ∈ H`, which are attached by the maps `e_h` and by the identity.

In the applications, `P` is the poset of the combinatorial types of `n` unordered points on a graph,
`X` is the part where a given vertex is empty, `Y` is the part where the vertex is occupied, and `H`
is the set of the ends of edges at the vertex, on which the point can move away from it.

## Main results

* `TopComb.IsVertexExpansion.exists_exact`: the exact sequence
  `⋯ → H_i(Y)^H → H_i(X) ⊕ H_i(Y) → H_i(P) → H_{i-1}(Y)^H → ⋯`.
* `TopComb.exists_coker_expansionMap`: the cokernel of the map `H_i(Y)^H → H_i(X) ⊕ H_i(Y)`, if all
  elements of `X` can be reduced to elements of a subposet `X₀` by replacing the maps `e_h` by one
  of them.
* `TopComb.IsVertexExpansion.free_and_finrank`: in this case, over a principal ideal domain, the
  homology of `P` is free if the homology of `X` and `Y` is, with a formula for the ranks.

## References

* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
* D. Farley, *Homology of tree braid groups*, in: Topological and Asymptotic Aspects of Group
  Theory, Contemp. Math. 394 (2006), 101–112.
-/

@[expose] public section

noncomputable section

open Set

universe w

namespace TopComb

variable {H X Y P : Type w} [PartialOrder X] [PartialOrder Y] [PartialOrder P]

/-- The poset `P` is the disjoint union of `X`, of `Y` and of `H × Y`, where `(h, y)` is above the
elements `x ≤ e h y` of `X` and `y' ≤ y` of `Y`. -/
structure IsVertexExpansion (e : H → Y →o X) (a : X →o P) (b : Y →o P) (c : H → Y →o P) :
    Prop where
  /-- Every element is in one of the three parts. -/
  exists_eq : ∀ p, (∃ x, a x = p) ∨ (∃ y, b y = p) ∨ ∃ h y, c h y = p
  /-- The order of `X`. -/
  a_le : ∀ {x x'}, a x ≤ a x' → x ≤ x'
  /-- The order of `Y`. -/
  b_le : ∀ {y y'}, b y ≤ b y' → y ≤ y'
  /-- The order of `H × Y`. -/
  c_le : ∀ {h h' y y'}, c h y ≤ c h' y' → h = h' ∧ y ≤ y'
  /-- The elements of `X` below an element of `H × Y`. -/
  a_le_c : ∀ {x h y}, a x ≤ c h y ↔ x ≤ e h y
  /-- The elements of `Y` below an element of `H × Y`. -/
  b_le_c : ∀ {y' h y}, b y' ≤ c h y ↔ y' ≤ y
  /-- No element of `H × Y` is below an element of `X`. -/
  not_c_le_a : ∀ {h y x}, ¬c h y ≤ a x
  /-- No element of `H × Y` is below an element of `Y`. -/
  not_c_le_b : ∀ {h y y'}, ¬c h y ≤ b y'
  /-- No element of `X` is below an element of `Y`. -/
  not_a_le_b : ∀ {x y}, ¬a x ≤ b y
  /-- No element of `Y` is below an element of `X`. -/
  not_b_le_a : ∀ {y x}, ¬b y ≤ a x

section Maps

variable [Fintype H] (R : Type w) [CommRing R] (i : ℕ)

/-- The map `H_i(Y)^H → H_i(X) ⊕ H_i(Y)`, `(m_h) ↦ (∑ e_h(m_h), ∑ m_h)`. -/
def expansionMap (e : H → Y →o X) :
    (H → orderHomology R i Y) →ₗ[R] orderHomology R i X × orderHomology R i Y :=
  LinearMap.prod (∑ h, (orderHomologyMap R i (e h)).comp (LinearMap.proj h))
    (∑ h, LinearMap.proj h)

variable {R i}

theorem expansionMap_apply (e : H → Y →o X) (m : H → orderHomology R i Y) :
    expansionMap R i e m = (∑ h, orderHomologyMap R i (e h) (m h), ∑ h, m h) := by
  simp [expansionMap]

end Maps

/-- A monotone map that reflects the order and has a greatest element below each point induces an
isomorphism in homology. -/
theorem bijective_orderHomologyMap_of_forall_exists {R : Type w} [CommRing R] (i : ℕ) {a : X →o P}
    (ha : ∀ {x x'}, a x ≤ a x' → x ≤ x') (h : ∀ p, ∃ r, ∀ x, a x ≤ p ↔ x ≤ r) :
    Function.Bijective (orderHomologyMap R i a) := by
  choose ρ hρ using h
  let ρ' : P →o X := ⟨ρ, fun p q hpq => (hρ q _).1 (((hρ p _).2 le_rfl).trans hpq)⟩
  have h1 : ρ'.comp a = OrderHom.id := OrderHom.ext _ _ (funext fun x =>
    le_antisymm (ha ((hρ (a x) _).2 le_rfl)) ((hρ (a x) _).1 le_rfl))
  exact (orderHomologyEquiv a ρ' h1 fun p => (hρ p _).2 le_rfl).bijective

/-! ### The exact sequence -/

namespace IsVertexExpansion

variable {e : H → Y →o X} {a : X →o P} {b : Y →o P} {c : H → Y →o P}

/-- The part of a vertex expansion that is the union of `X` and `H × Y`. -/
private def left (a : X →o P) (c : H → Y →o P) : Set P :=
  {p | (∃ x, a x = p) ∨ ∃ h y, c h y = p}

private def aLeft (a : X →o P) (c : H → Y →o P) : X →o left a c :=
  ⟨fun x => ⟨a x, Or.inl ⟨x, rfl⟩⟩, fun _ _ h => a.monotone h⟩

private def cInter (a : X →o P) (b : Y →o P) (c : H → Y →o P) (h : H) :
    Y →o ↥(left a c ∩ left b c) :=
  ⟨fun y => ⟨c h y, Or.inr ⟨h, y, rfl⟩, Or.inr ⟨h, y, rfl⟩⟩, fun _ _ h' => (c h).monotone h'⟩

variable (hP : IsVertexExpansion e a b c)

include hP

private theorem exists_c {p : P} (hp : p ∈ left a c ∩ left b c) : ∃ h y, c h y = p := by
  obtain ⟨⟨x, rfl⟩ | h1, ⟨y, h⟩ | h2⟩ := hp
  · exact (hP.not_b_le_a h.le).elim
  · exact h2
  · exact h1
  · exact h1

private theorem mem_or_mem (p q : P) (hpq : p ≤ q) :
    p ∈ left a c ∧ q ∈ left a c ∨ p ∈ left b c ∧ q ∈ left b c := by
  have ha : ∀ x, a x ∈ left a c := fun x => Or.inl ⟨x, rfl⟩
  have hb : ∀ y, b y ∈ left b c := fun y => Or.inl ⟨y, rfl⟩
  have hc : ∀ h y, c h y ∈ left a c := fun h y => Or.inr ⟨h, y, rfl⟩
  have hc' : ∀ h y, c h y ∈ left b c := fun h y => Or.inr ⟨h, y, rfl⟩
  rcases hP.exists_eq p with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨h, y, rfl⟩ <;>
    rcases hP.exists_eq q with ⟨x', rfl⟩ | ⟨y', rfl⟩ | ⟨h', y', rfl⟩
  · exact Or.inl ⟨ha _, ha _⟩
  · exact (hP.not_a_le_b hpq).elim
  · exact Or.inl ⟨ha _, hc _ _⟩
  · exact (hP.not_b_le_a hpq).elim
  · exact Or.inr ⟨hb _, hb _⟩
  · exact Or.inr ⟨hb _, hc' _ _⟩
  · exact (hP.not_c_le_a hpq).elim
  · exact (hP.not_c_le_b hpq).elim
  · exact Or.inl ⟨hc _ _, hc _ _⟩

variable (R : Type w) [CommRing R] (i : ℕ)

private theorem bijective_aLeft : Function.Bijective (orderHomologyMap R i (aLeft a c)) := by
  refine bijective_orderHomologyMap_of_forall_exists i (fun h => hP.a_le h) ?_
  rintro ⟨_, ⟨x', rfl⟩ | ⟨h, y, rfl⟩⟩
  · exact ⟨x', fun x => ⟨fun h => hP.a_le h, fun h => a.monotone h⟩⟩
  · exact ⟨e h y, fun x => hP.a_le_c⟩

private theorem bijective_bLeft : Function.Bijective (orderHomologyMap R i (aLeft b c)) := by
  refine bijective_orderHomologyMap_of_forall_exists i (fun h => hP.b_le h) ?_
  rintro ⟨_, ⟨x', rfl⟩ | ⟨h, y, rfl⟩⟩
  · exact ⟨x', fun x => ⟨fun h => hP.b_le h, fun h => b.monotone h⟩⟩
  · exact ⟨y, fun x => hP.b_le_c⟩

variable [Fintype H]

private theorem bijective_sum_cInter : Function.Bijective fun m : H → orderHomology R i Y =>
    ∑ h, orderHomologyMap R i (cInter a b c h) (m h) := by
  classical
  choose f y hy using fun p : ↥(left a c ∩ left b c) => hP.exists_c p.2
  have hf : ∀ h y, f (cInter a b c h y) = h := fun h y => (hP.c_le (hy (cInter a b c h y)).le).1
  have hf' : ∀ p q, p ≤ q → f p = f q := fun p q hpq =>
    (hP.c_le ((hy p).le.trans ((show p.1 ≤ q.1 from hpq).trans (hy q).ge))).1
  let ψ : ∀ h, Y ≃o {p | f p = h} := fun h =>
    { toFun := fun y => ⟨cInter a b c h y, hf h y⟩
      invFun := fun p => y p.1
      left_inv := fun y' => le_antisymm (hP.c_le (hy (cInter a b c h y')).le).2
        (hP.c_le (hy (cInter a b c h y')).ge).2
      right_inv := by
        rintro ⟨p, rfl⟩
        exact Subtype.ext (Subtype.ext (hy p))
      map_rel_iff' := ⟨fun h => (hP.c_le h).2, fun h' => (c h).monotone h'⟩ }
  have h1 : ∀ m : H → orderHomology R i Y, orderHomologyPiEquiv (R := R) (i := i) hf'
      (fun h => orderHomologyCongr (R := R) (i := i) (ψ h) (m h)) =
        ∑ h, orderHomologyMap R i (cInter a b c h) (m h) := fun m => by
    rw [orderHomologyPiEquiv_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    have h2 : (OrderHom.Subtype.val (· ∈ {p | f p = h})).comp (ψ h : Y →o _) = cInter a b c h :=
      rfl
    rw [← h2, orderHomologyMap_comp]
    rfl
  have h3 := (orderHomologyPiEquiv (R := R) (i := i) hf').bijective.comp
    (Function.Bijective.piMap fun h => (orderHomologyCongr (R := R) (i := i) (ψ h)).bijective)
  exact (funext h1 : _ = _) ▸ h3

private theorem sum_left (m : H → orderHomology R i Y) :
    orderHomologyMap R i (inclusionHom inter_subset_left)
        (∑ h, orderHomologyMap R i (cInter a b c h) (m h)) =
      orderHomologyMap R i (aLeft a c) (expansionMap R i e m).1 := by
  rw [expansionMap_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← orderHomologyMap_comp, ← orderHomologyMap_comp]
  exact congrArg (· (m h)) (orderHomologyMap_eq_of_le (R := R) (i := i)
    (f := (aLeft a c).comp (e h))
    (g := (inclusionHom inter_subset_left).comp (cInter a b c h)) fun y =>
      show a (e h y) ≤ c h y from hP.a_le_c.2 le_rfl).symm

private theorem sum_right (m : H → orderHomology R i Y) :
    orderHomologyMap R i (inclusionHom inter_subset_right)
        (∑ h, orderHomologyMap R i (cInter a b c h) (m h)) =
      orderHomologyMap R i (aLeft b c) (expansionMap R i e m).2 := by
  rw [expansionMap_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← orderHomologyMap_comp]
  exact congrArg (· (m h)) (orderHomologyMap_eq_of_le (R := R) (i := i) (f := aLeft b c)
    (g := (inclusionHom inter_subset_right).comp (cInter a b c h)) fun y =>
      show b y ≤ c h y from hP.b_le_c.2 le_rfl).symm

/-- **The exact sequence of a vertex expansion.** There are linear maps
`π_i : H_i(X) ⊕ H_i(Y) → H_i(P)` and `δ_i : H_{i+1}(P) → H_i(Y)^H` such that the sequence
`⋯ → H_i(Y)^H → H_i(X) ⊕ H_i(Y) → H_i(P) → H_{i-1}(Y)^H → ⋯` is exact. -/
theorem exists_exact :
    ∃ (π : ∀ i, orderHomology R i X × orderHomology R i Y →ₗ[R] orderHomology R i P)
      (δ : ∀ i, orderHomology R (i + 1) P →ₗ[R] H → orderHomology R i Y),
      (∀ i, LinearMap.ker (π i) = LinearMap.range (expansionMap R i e)) ∧
      (∀ i, LinearMap.ker (δ i) = LinearMap.range (π (i + 1))) ∧
      (∀ i, LinearMap.range (δ i) = LinearMap.ker (expansionMap R i e)) ∧
      Function.Surjective (π 0) := by
  have hMV := hP.mem_or_mem
  choose δ hδ hδ' using exists_orderHomology_δ hMV R
  let γ : ∀ i, (H → orderHomology R i Y) ≃ₗ[R] orderHomology R i ↥(left a c ∩ left b c) :=
    fun i => LinearEquiv.ofBijective
      (∑ h, (orderHomologyMap R i (cInter a b c h)).comp (LinearMap.proj h)) (by
        convert hP.bijective_sum_cInter R i using 1
        ext m
        simp)
  have hγ : ∀ i m, γ i m = ∑ h, orderHomologyMap R i (cInter a b c h) (m h) := fun i m => by
    simp [γ]
  let π : ∀ i, orderHomology R i X × orderHomology R i Y →ₗ[R] orderHomology R i P := fun i =>
    ((orderHomologyIncl R i (left a c)).comp (orderHomologyMap R i (aLeft a c))).coprod
      (-(orderHomologyIncl R i (left b c)).comp (orderHomologyMap R i (aLeft b c)))
  have hπ : ∀ i x y, π i (x, y) =
      orderHomologyIncl R i (left a c) (orderHomologyMap R i (aLeft a c) x) +
        orderHomologyIncl R i (left b c) (-orderHomologyMap R i (aLeft b c) y) := fun i x y => by
    simp [π]
  have hsurj : ∀ i z, (∃ a' b', orderHomologyIncl R i (left a c) a' +
      orderHomologyIncl R i (left b c) b' = z) ↔ ∃ m, π i m = z := fun i z => by
    constructor
    · rintro ⟨a', b', rfl⟩
      obtain ⟨x, rfl⟩ := (hP.bijective_aLeft R i).2 a'
      obtain ⟨y, hy⟩ := (hP.bijective_bLeft R i).2 (-b')
      exact ⟨(x, y), by rw [hπ, hy, neg_neg]⟩
    · rintro ⟨⟨x, y⟩, rfl⟩
      exact ⟨_, _, (hπ i x y).symm⟩
  refine ⟨π, fun i => (γ i).symm.toLinearMap.comp (δ i), fun i => ?_, fun i => ?_, fun i => ?_,
    fun z => (hsurj 0 z).1 (orderHomology_zero_eq_add hMV z)⟩
  · ext ⟨x, y⟩
    rw [LinearMap.mem_ker, LinearMap.mem_range, hπ]
    constructor
    · intro h
      obtain ⟨z, h1, h2⟩ := orderHomology_mayerVietoris hMV _ _ h
      obtain ⟨m, rfl⟩ := (γ i).surjective z
      rw [hγ, hP.sum_left] at h1
      rw [hγ, hP.sum_right] at h2
      exact ⟨m, Prod.ext ((hP.bijective_aLeft R i).1 h1)
        ((hP.bijective_bLeft R i).1 (neg_injective h2))⟩
    · rintro ⟨m, hm⟩
      have h1 := hP.sum_left R i m
      have h2 := hP.sum_right R i m
      rw [hm] at h1 h2
      dsimp only at h1 h2
      rw [← h1, ← h2, map_neg, orderHomologyIncl, orderHomologyIncl, ← orderHomologyMap_comp,
        ← orderHomologyMap_comp]
      exact add_neg_cancel _
  · ext z
    rw [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.comp_apply, ← hsurj, ← hδ']
    exact (γ i).symm.map_eq_zero_iff
  · ext m
    rw [LinearMap.mem_ker, LinearMap.mem_range, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
      ← map_eq_zero_iff _ (hP.bijective_aLeft R i).1,
      ← map_eq_zero_iff _ (hP.bijective_bLeft R i).1, ← hP.sum_left, ← hP.sum_right, ← hγ, hδ]
    exact exists_congr fun z => (γ i).symm_apply_eq

end IsVertexExpansion

/-! ### The cokernel -/

section Cokernel

variable {R : Type w} [CommRing R] {i : ℕ} {D : Type w} [Finite D] {e : H → Y →o X} {h₀ : H}
  {r : X →o X} {w : X → ℕ} {f : X → D}

/-- The data that reduce the elements of `X` to the fixed points of a monotone map `r`: if `x` is
not a fixed point, then `x = e h y` for some `h` and `y`, and the replacement of `x` by `e h₀ y`
does not change `r x` and makes the weight `w x` smaller. The choice of `h` and `y` is uniform on
the fibres of a map `f` that is constant on the pairs of comparable elements. -/
structure IsExpansionReduction (e : H → Y →o X) (h₀ : H) (r : X →o X) (w : X → ℕ)
    (f : X → D) : Prop where
  /-- The map `r` is a projection. -/
  idem : ∀ x, r (r x) = r x
  /-- The map `r` does not distinguish the maps `e h`. -/
  apply_e : ∀ h y, r (e h y) = r (e h₀ y)
  /-- The map `f` is constant on the pairs of comparable elements. -/
  eq_of_le : ∀ x x', x ≤ x' → f x = f x'
  /-- The reduction. -/
  exists_section : ∀ d, (∀ x, f x = d → r x = x) ∨ ∃ h, ∃ s : {x | f x = d} →o Y,
    ∀ x, e h (s x) = x ∧ w (e h₀ (s x)) < w x

variable [Fintype H]

/-- The images of the elements of `H_i(Y)^H` with sum zero. -/
private def relations (R : Type w) [CommRing R] (i : ℕ) (e : H → Y →o X) :
    Submodule R (orderHomology R i X) :=
  (LinearMap.range (expansionMap R i e)).comap (LinearMap.inl R _ _)

private theorem sub_mem_relations (h h' : H) (m : orderHomology R i Y) :
    orderHomologyMap R i (e h) m - orderHomologyMap R i (e h') m ∈ relations R i e := by
  classical
  refine ⟨Pi.single h m - Pi.single h' m, ?_⟩
  have key : ∀ h, expansionMap R i e (Pi.single h m) = (orderHomologyMap R i (e h) m, m) :=
    fun h => by
      rw [expansionMap_apply, Finset.sum_eq_single h, Finset.sum_eq_single h]
      · simp
      · exact fun k _ hk => Pi.single_eq_of_ne hk _
      · exact fun h' => absurd (Finset.mem_univ h) h'
      · exact fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero]
      · exact fun h' => absurd (Finset.mem_univ h) h'
  rw [map_sub, key, key]
  simp

private theorem sub_mem_relations_of_weight (hr : IsExpansionReduction e h₀ r w f) (N : ℕ) :
    ∀ (Z : Type w) [PartialOrder Z] (g : Z →o X), (∀ z, w (g z) < N) → ∀ m : orderHomology R i Z,
      orderHomologyMap R i g m - orderHomologyMap R i (r.comp g) m ∈ relations R i e := by
  classical
  have := Fintype.ofFinite D
  induction N with
  | zero =>
    intro Z _ g hg m
    have : g ≤ r.comp g := fun z => absurd (hg z) (Nat.not_lt_zero _)
    rw [orderHomologyMap_eq_of_le this, sub_self]
    exact zero_mem _
  | succ N ih =>
    intro Z _ g hg m
    have hfg : ∀ p q, p ≤ q → (f ∘ g) p = (f ∘ g) q := fun p q h => hr.eq_of_le _ _ (g.monotone h)
    obtain ⟨m, rfl⟩ := (orderHomologyPiEquiv (R := R) (i := i) hfg).surjective m
    rw [orderHomologyPiEquiv_apply, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun d _ => ?_
    rw [← orderHomologyMap_comp, ← orderHomologyMap_comp]
    rcases hr.exists_section d with h | ⟨h, s, hs⟩
    · have : (r.comp g).comp (OrderHom.Subtype.val (· ∈ {z | (f ∘ g) z = d})) =
        g.comp (OrderHom.Subtype.val (· ∈ {z | (f ∘ g) z = d})) :=
          OrderHom.ext _ _ (funext fun z => h _ z.2)
      rw [this, sub_self]
      exact zero_mem _
    · let s' : {z | (f ∘ g) z = d} →o Y :=
        s.comp ⟨fun z => ⟨g z.1, z.2⟩, fun _ _ h => g.monotone h⟩
      have h1 : g.comp (OrderHom.Subtype.val (· ∈ {z | (f ∘ g) z = d})) = (e h).comp s' :=
        OrderHom.ext _ _ (funext fun z => (hs ⟨g z.1, z.2⟩).1.symm)
      have h2 : (r.comp g).comp (OrderHom.Subtype.val (· ∈ {z | (f ∘ g) z = d})) =
          r.comp ((e h₀).comp s') := OrderHom.ext _ _ (funext fun z =>
        (congrArg r (hs ⟨g z.1, z.2⟩).1.symm).trans (hr.apply_e h _))
      rw [h1, h2, ← sub_add_sub_cancel _ (orderHomologyMap R i ((e h₀).comp s') (m d)),
        orderHomologyMap_comp, orderHomologyMap_comp (e h₀)]
      refine add_mem (sub_mem_relations h h₀ _) ?_
      rw [← orderHomologyMap_comp]
      exact ih _ _ (fun z => (hs ⟨g z.1, z.2⟩).2.trans_le (Nat.le_of_lt_succ (hg z.1))) _

/-- The projection of `X` to the fixed points of `r`. -/
def IsExpansionReduction.proj (hr : IsExpansionReduction e h₀ r w f) : X →o {x | r x = x} :=
  ⟨fun x => ⟨r x, hr.idem x⟩, fun _ _ h => r.monotone h⟩

omit [Finite D] [Fintype H] in
theorem IsExpansionReduction.proj_comp_val (hr : IsExpansionReduction e h₀ r w f)
    (m : orderHomology R i {x | r x = x}) :
    orderHomologyMap R i hr.proj (orderHomologyIncl R i {x | r x = x} m) = m := by
  rw [← orderHomologyMap_comp]
  have : hr.proj.comp (OrderHom.Subtype.val (· ∈ {x | r x = x})) = OrderHom.id :=
    OrderHom.ext _ _ (funext fun x => Subtype.ext x.2)
  rw [this, orderHomologyMap_id]

/-- **The cokernel** of the map `H_i(Y)^H → H_i(X) ⊕ H_i(Y)` is the homology of the poset of the
fixed points of the reduction, if the weights are bounded. -/
theorem exists_coker_expansionMap (hr : IsExpansionReduction e h₀ r w f) {N : ℕ}
    (hN : ∀ x, w x < N) :
    ∃ ε : orderHomology R i X × orderHomology R i Y →ₗ[R] orderHomology R i {x | r x = x},
      Function.Surjective ε ∧ LinearMap.ker ε = LinearMap.range (expansionMap R i e) := by
  classical
  let ε : orderHomology R i X × orderHomology R i Y →ₗ[R] orderHomology R i {x | r x = x} :=
    (orderHomologyMap R i hr.proj).coprod (-(orderHomologyMap R i (hr.proj.comp (e h₀))))
  have hε : ∀ x y, ε (x, y) = orderHomologyMap R i hr.proj x -
      orderHomologyMap R i hr.proj (orderHomologyMap R i (e h₀) y) := fun x y => by
    simp [ε, ← orderHomologyMap_comp, sub_eq_add_neg]
  refine ⟨ε, fun m => ⟨(orderHomologyIncl R i _ m, 0), ?_⟩, le_antisymm ?_ ?_⟩
  · rw [hε, map_zero, map_zero, sub_zero, hr.proj_comp_val]
  · rintro ⟨x, y⟩ h
    rw [LinearMap.mem_ker, hε, ← map_sub] at h
    have h1 : orderHomologyMap R i r (x - orderHomologyMap R i (e h₀) y) = 0 := by
      have : r = (OrderHom.Subtype.val (· ∈ {x | r x = x})).comp hr.proj := rfl
      rw [this, orderHomologyMap_comp, h, map_zero]
    have h2 := sub_mem_relations_of_weight (R := R) (i := i) hr N X OrderHom.id hN
      (x - orderHomologyMap R i (e h₀) y)
    rw [orderHomologyMap_id, OrderHom.comp_id, h1, sub_zero] at h2
    obtain ⟨m, hm⟩ := h2
    refine ⟨m + Pi.single h₀ y, ?_⟩
    rw [map_add, hm, expansionMap_apply, Finset.sum_eq_single h₀, Finset.sum_eq_single h₀]
    · simp
    · exact fun k _ hk => Pi.single_eq_of_ne hk _
    · exact fun h' => absurd (Finset.mem_univ _) h'
    · exact fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · rintro _ ⟨m, rfl⟩
    rw [LinearMap.mem_ker, expansionMap_apply, hε, map_sum, map_sum, map_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← orderHomologyMap_comp, ← orderHomologyMap_comp]
    exact congrArg (fun g => orderHomologyMap R i g (m h))
      (OrderHom.ext _ _ (funext fun y => Subtype.ext (hr.apply_e h y)))

end Cokernel

/-! ### Ranks -/

section Rank

open Module

variable {R : Type w} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- An extension of finitely generated free modules over a principal ideal domain. -/
theorem free_and_finrank_of_ker_of_range {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) [Module.Free R (LinearMap.ker f)]
    [Module.Finite R (LinearMap.ker f)] [Module.Free R (LinearMap.range f)]
    [Module.Finite R (LinearMap.range f)] : Module.Free R M ∧ Module.Finite R M ∧
      finrank R M = finrank R (LinearMap.ker f) + finrank R (LinearMap.range f) := by
  have : Module.Finite R (M ⧸ LinearMap.ker f) := Module.Finite.equiv f.quotKerEquivRange.symm
  have : Module.Finite R M := Module.Finite.of_submodule_quotient (LinearMap.ker f)
  have h0 : Module.IsTorsionFree R M := .of_smul_eq_zero fun c m h => by
    refine or_iff_not_imp_left.2 fun hc => ?_
    have h1 : c • (⟨f m, m, rfl⟩ : LinearMap.range f) = 0 :=
      Subtype.ext ((f.map_smul c m).symm.trans (by rw [h, map_zero]; rfl))
    have h2 : f m = 0 := congrArg Subtype.val ((smul_eq_zero.1 h1).resolve_left hc)
    have h3 : c • (⟨m, h2⟩ : LinearMap.ker f) = 0 := Subtype.ext h
    exact congrArg Subtype.val ((smul_eq_zero.1 h3).resolve_left hc)
  exact ⟨inferInstance, this, by rw [add_comm, LinearMap.finrank_range_add_finrank_ker]⟩

variable [Fintype H] {D : Type w} [Finite D] {e : H → Y →o X} {h₀ : H} {r : X →o X} {w : X → ℕ}
  {f : X → D} {a : X →o P} {b : Y →o P} {c : H → Y →o P}

/-- **The homology of a vertex expansion with a reduction.** Let `R` be a principal ideal domain,
and let the homology of `X` and `Y` be free and finitely generated. Then the homology of `P` is free
and finitely generated. Its ranks are given by
`rank H_0(P) = rank H_0(X₀)` and
`rank H_{i+1}(P) + rank H_i(X) + rank H_i(Y) =
  rank H_{i+1}(X₀) + rank H_i(X₀) + |H| * rank H_i(Y)`,
where `X₀` is the poset of the fixed points of the reduction. -/
theorem IsVertexExpansion.free_and_finrank (hP : IsVertexExpansion e a b c)
    (hr : IsExpansionReduction e h₀ r w f) {N : ℕ} (hN : ∀ x, w x < N)
    (hX : ∀ i, Module.Free R (orderHomology R i X) ∧ Module.Finite R (orderHomology R i X))
    (hY : ∀ i, Module.Free R (orderHomology R i Y) ∧ Module.Finite R (orderHomology R i Y)) :
    (∀ i, Module.Free R (orderHomology R i P) ∧ Module.Finite R (orderHomology R i P)) ∧
      finrank R (orderHomology R 0 P) = finrank R (orderHomology R 0 {x | r x = x}) ∧
      ∀ i, finrank R (orderHomology R (i + 1) P) + finrank R (orderHomology R i X) +
        finrank R (orderHomology R i Y) = finrank R (orderHomology R (i + 1) {x | r x = x}) +
          finrank R (orderHomology R i {x | r x = x}) +
            Fintype.card H * finrank R (orderHomology R i Y) := by
  obtain ⟨π, δ, h1, h2, h3, h4⟩ := hP.exists_exact R
  choose ε hε hε' using fun i => exists_coker_expansionMap (R := R) (i := i) hr hN
  have := fun i => (hX i).1
  have := fun i => (hX i).2
  have := fun i => (hY i).1
  have := fun i => (hY i).2
  have hX₀ : ∀ i, Module.Free R (orderHomology R i {x | r x = x}) ∧
      Module.Finite R (orderHomology R i {x | r x = x}) := fun i =>
    ⟨Module.Free.of_equiv (LinearEquiv.ofInjective (orderHomologyIncl R i {x | r x = x})
      (Function.LeftInverse.injective hr.proj_comp_val)).symm, Module.Finite.of_surjective _ (hε i)⟩
  have := fun i => (hX₀ i).1
  have := fun i => (hX₀ i).2
  -- The image of `H_i(X) ⊕ H_i(Y)` in the homology of `P`.
  have eπ : ∀ i, orderHomology R i {x | r x = x} ≃ₗ[R] LinearMap.range (π i) := fun i =>
    ((ε i).quotKerEquivOfSurjective (hε i)).symm.trans
      ((Submodule.quotEquivOfEq _ _ ((hε' i).trans (h1 i).symm)).trans (π i).quotKerEquivRange)
  have h5 : ∀ i, finrank R (LinearMap.range (expansionMap R i e)) +
      finrank R (orderHomology R i {x | r x = x}) =
        finrank R (orderHomology R i X) + finrank R (orderHomology R i Y) := fun i => by
    have h := LinearMap.finrank_range_add_finrank_ker (ε i)
    rw [hε' i, LinearMap.range_eq_top.2 (hε i), finrank_top, finrank_prod] at h
    omega
  have h6 : ∀ i, finrank R (LinearMap.range (expansionMap R i e)) +
      finrank R (LinearMap.ker (expansionMap R i e)) =
        Fintype.card H * finrank R (orderHomology R i Y) := fun i => by
    rw [LinearMap.finrank_range_add_finrank_ker, finrank_pi_fintype]
    simp
  have h0 : LinearMap.range (π 0) ≃ₗ[R] orderHomology R 0 P :=
    LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 h4)
  have key : ∀ i, Module.Free R (orderHomology R (i + 1) P) ∧
      Module.Finite R (orderHomology R (i + 1) P) ∧ finrank R (orderHomology R (i + 1) P) =
        finrank R (orderHomology R (i + 1) {x | r x = x}) +
          finrank R (LinearMap.ker (expansionMap R i e)) := fun i => by
    have e1 := (eπ (i + 1)).trans (LinearEquiv.ofEq _ _ (h2 i).symm)
    have e2 := LinearEquiv.ofEq _ _ (h3 i).symm
    have := Module.Free.of_equiv e1
    have := Module.Finite.equiv e1
    have := Module.Free.of_equiv e2
    have := Module.Finite.equiv e2
    obtain ⟨h7, h8, h9⟩ := free_and_finrank_of_ker_of_range (δ i)
    exact ⟨h7, h8, by rw [h9, e1.finrank_eq, e2.finrank_eq]⟩
  refine ⟨fun i => ?_, ((eπ 0).trans h0).finrank_eq.symm, fun i => ?_⟩
  · cases i with
    | zero => exact ⟨.of_equiv ((eπ 0).trans h0), .equiv ((eπ 0).trans h0)⟩
    | succ i => exact ⟨(key i).1, (key i).2.1⟩
  · have h7 := (key i).2.2
    have h8 := h5 i
    have h9 := h6 i
    omega

end Rank

end TopComb
