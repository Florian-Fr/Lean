module

public import TopComb.EquivariantDiagonal.HomologicalEmbedding
public import TopComb.Homology.HomologyConn
public import TopComb.Index.Conn
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

/-!
# Homological embeddings from families of highly connected sets

Let `U` be a monotone map from the finite sets of vertices to the subsets of a space `M`, and let
`x v` be a point of `U {v}` for every vertex `v`.  If the reduced homology modulo two of `U s`
vanishes in the degrees below `k` for all nonempty `s` with at most `k + 1` elements, then there is
a chain map `a` from the chains of the complete complex of dimension `k` on the vertices to the
singular chains of `M` such that `a(v)` is the point `x v` and `a(s)` is a chain in `U s`
(`TopComb.Heawood.exists_chain_family`).  It is constructed by induction over the skeleta.

If `U s` and `U t` are disjoint for disjoint sets `s` and `t`, then `a` is a homological
`ℤ/2`-embedding of the complete complex of dimension `k`
(`TopComb.Heawood.exists_isHomologicalEmbedding`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TopComb TopComb.InvolutionDegree TopComb.EquivariantDiagonal

namespace TopComb.Heawood

set_option backward.isDefEq.respectTransparency false

variable {X M V : Type} [TopologicalSpace X] [TopologicalSpace M] {k q : ℕ}

/-- The reduced homology modulo two of a `d`-connected space vanishes in the degrees up to `d`. -/
theorem homologyConnGE_of_connGE {d : ℕ} (h : ConnGE X d) : HomologyConnGE (ZMod 2) X d := by
  have h1 : TopologicalSpace.IsNConnected d X := connGE_natCast_iff.1 h
  have h2 : PathConnectedSpace X := connGE_zero_iff.1 (h.mono (by omega))
  refine ⟨fun _ => h2.nonempty, fun i hi => ?_⟩
  cases i with
  | zero => exact isZero_reducedSingularHomologyFunctor_zero _ (TopCat.of X)
  | succ i =>
    exact (h1.isZero_singularHomology (ZMod 2) (by omega) (by omega)).of_iso
      ((reducedSingularHomologySuccIso _ i).app _)

/-- A chain of degree zero of a point is determined by the sum of its coefficients. -/
theorem augm_smul_unit (c : Chain PUnit 0) : augm c • simplexChain (pt PUnit.unit) = c := by
  have h2 : (augm (X := PUnit)).smulRight (simplexChain (pt PUnit.unit)) = LinearMap.id := by
    refine singularChains_linearMap_ext fun σ => ?_
    obtain rfl : σ = pt PUnit.unit := TopCat.toSSetObj₀Equiv.injective (Subsingleton.elim _ _)
    refine Eq.trans (b := augm (simplexChain (pt PUnit.unit)) • simplexChain (pt PUnit.unit))
      rfl ?_
    rw [augm, ev_simplexChain, one_smul]
    rfl
  exact LinearMap.congr_fun h2 c

/-- Let the reduced homology of `X` vanish in the degrees below `k`. Then every cycle of degree
`q < k`, with coefficient sum zero if `q = 0`, is a boundary. -/
theorem exists_eq_bd_of_vanishes (hX : HomologyConnGE (ZMod 2) X ((k : ℤ) - 1)) (hq : q < k)
    {c : Chain X q}
    (hc : IsCyc q c) (h0 : ∀ c' : Chain X 0, HEq c c' → q = 0 → augm c' = 0) :
    ∃ y, c = bd X q y := by
  cases q with
  | zero =>
    obtain ⟨a, ha⟩ := hc.exists_isCls
    refine ha.eq_zero_iff.1 (aug_injective (hX.2 0 (by omega)) ?_)
    rw [map_zero]
    refine (ha.map (.const X PUnit.unit)).unique ?_
    have h1 : augm (push (.const X PUnit.unit) 0 c) = 0 :=
      (ev_push _ _ c).trans (h0 c HEq.rfl rfl)
    rw [← augm_smul_unit (push _ 0 c), h1, zero_smul]
    exact isCls_zero
  | succ q =>
    exact exists_eq_bd ((hX.2 (q + 1) (by omega)).of_iso
      ((reducedSingularHomologySuccIso coeffTwo q).app _).symm) hc

/-- The version of `exists_eq_bd_of_vanishes` for chains in a subset. -/
theorem exists_eq_bd_mem_supp {A : Set M} (hA : HomologyConnGE (ZMod 2) A ((k : ℤ) - 1))
    (hq : q < k)
    {c : Chain M q} (hcA : c ∈ InvolutionDegree.supp A q) (hc : IsCyc q c)
    (h0 : ∀ c' : Chain M 0, HEq c c' → q = 0 → augm c' = 0) :
    ∃ y ∈ InvolutionDegree.supp A (q + 1), bd M q y = c := by
  obtain ⟨c', rfl⟩ := mem_supp_iff_exists.1 hcA
  obtain ⟨y, rfl⟩ := exists_eq_bd_of_vanishes hA hq (isCyc_of_push_incl hc) (by
    rintro c'' h rfl
    obtain rfl := eq_of_heq h
    exact (ev_push (incl A) _ _).symm.trans (h0 _ HEq.rfl rfl))
  exact ⟨push (incl A) (q + 1) y, mem_supp_iff_exists.2 ⟨y, rfl⟩, bd_push _ _ _⟩

/-- In a double sum over the ordered pairs of distinct elements of a set every value of a function
of the remaining set occurs twice. -/
theorem sum_erase_erase {A : Type*} [AddCommGroup A] [Module (ZMod 2) A] [DecidableEq V]
    (s : Finset V) (f : Finset V → A) : ∑ x ∈ s, ∑ y ∈ s.erase x, f ((s.erase x).erase y) = 0 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ -
    simp only
    rw [Finset.erase_right_comm]
    have : (2 : ZMod 2) • f ((s.erase y).erase x) = 0 := by
      rw [show (2 : ZMod 2) = 0 from rfl, zero_smul]
    rwa [two_smul] at this
  · rintro ⟨x, y⟩ hp - h
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp
    exact hp.2.1 (congrArg Sigma.fst h)
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
    exact ⟨hp.2.2, fun h => hp.2.1 h.symm, hp.1⟩
  · intro _ _
    rfl

variable [DecidableEq V]

/-- **Chain maps carried by a family of highly connected sets.** -/
theorem exists_chain_family (U : Finset V → Set M) (hU : ∀ s t, s ⊆ t → U s ⊆ U t) (x : V → M)
    (hx : ∀ v, x v ∈ U {v})
    (hk : ∀ s : Finset V, s.Nonempty → s.card ≤ k + 1 →
      HomologyConnGE (ZMod 2) (U s) ((k : ℤ) - 1)) :
    ∃ a : ∀ q, Finset V → Chain M q, (∀ v, a 0 {v} = simplexChain (pt (x v))) ∧
      (∀ q ≤ k, ∀ s : Finset V, s.card = q + 1 → a q s ∈ InvolutionDegree.supp (U s) q) ∧
      ∀ q < k, ∀ s : Finset V, s.card = q + 2 →
        bd M q (a (q + 1) s) = ∑ y ∈ s, a q (s.erase y) := by
  classical
  suffices h : ∀ r ≤ k, ∃ a : ∀ q, Finset V → Chain M q,
      (∀ v, a 0 {v} = simplexChain (pt (x v))) ∧
      (∀ q ≤ r, ∀ s : Finset V, s.card = q + 1 → a q s ∈ InvolutionDegree.supp (U s) q) ∧
      ∀ q < r, ∀ s : Finset V, s.card = q + 2 →
        bd M q (a (q + 1) s) = ∑ y ∈ s, a q (s.erase y) from h k le_rfl
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨fun q => match q with
      | 0 => fun s => if h : ∃ v, s = {v} then simplexChain (pt (x h.choose)) else 0
      | _ + 1 => fun _ => 0, fun v => ?_, fun q hq s hs => ?_, fun q hq => by omega⟩
    · have h : ∃ w, ({v} : Finset V) = {w} := ⟨v, rfl⟩
      change dite _ _ _ = _
      rw [dite_eq_left h, ← Finset.singleton_inj.1 h.choose_spec]
    · obtain rfl : q = 0 := by omega
      have h : ∃ v, s = {v} := Finset.card_eq_one.1 hs
      change dite _ _ _ ∈ _
      rw [dite_eq_left h]
      have h1 : x h.choose ∈ U s := by
        have := hx h.choose
        rwa [← h.choose_spec] at this
      refine mem_supp_iff_exists.2 ⟨simplexChain (pt ⟨x h.choose, h1⟩), ?_⟩
      rw [push_simplexChain, push_pt]
      rfl
  | succ r ih =>
    intro hr
    obtain ⟨a, h0, hs, hb⟩ := ih (by omega)
    have step : ∀ s : Finset V, ∃ y : Chain M (r + 1), s.card = r + 2 →
        y ∈ InvolutionDegree.supp (U s) (r + 1) ∧ bd M r y = ∑ v ∈ s, a r (s.erase v) := by
      intro s
      by_cases hc : s.card = r + 2
      swap
      · exact ⟨0, fun h => absurd h hc⟩
      have hce : ∀ v ∈ s, (s.erase v).card = r + 1 := fun v hv => by
        rw [Finset.card_erase_of_mem hv, hc]; rfl
      obtain ⟨y, hy, hyb⟩ := exists_eq_bd_mem_supp (k := k) (A := U s) (q := r)
        (c := ∑ v ∈ s, a r (s.erase v)) (hk s (Finset.card_pos.1 (by omega)) (by omega)) (by omega)
        (Submodule.sum_mem _ fun v hv => supp_mono (hU _ _ (Finset.erase_subset v s)) r
          (hs r le_rfl _ (hce v hv)))
        (by
          cases r with
          | zero => trivial
          | succ r =>
            change bd M r _ = 0
            rw [map_sum, ← sum_erase_erase s (a r)]
            exact Finset.sum_congr rfl fun v hv => hb r (Nat.lt_succ_self r) _ (hce v hv))
        (by
          rintro c' h rfl
          obtain rfl := eq_of_heq h
          have h1 : ∀ v ∈ s, augm (a 0 (s.erase v)) = 1 := fun v hv => by
            obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (hce v hv)
            rw [hw, h0, augm, ev_simplexChain]
          rw [map_sum, Finset.sum_congr rfl h1, Finset.sum_const, hc]
          rfl)
      exact ⟨y, fun _ => ⟨hy, hyb⟩⟩
    choose y hy using step
    refine ⟨Function.update a (r + 1) y, fun v => ?_, fun q hq s hc => ?_, fun q hq s hc => ?_⟩
    · rw [Function.update_of_ne (by omega), h0]
    · rcases Nat.lt_or_eq_of_le hq with hq | rfl
      · rw [Function.update_of_ne (by omega)]
        exact hs q (by omega) s hc
      · rw [Function.update_self]
        exact (hy s hc).1
    · rw [Function.update_of_ne (show q ≠ r + 1 by omega)]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hq) with hq | rfl
      · rw [Function.update_of_ne (by omega)]
        exact hb q hq s hc
      · rw [Function.update_self]
        exact (hy s hc).2

/-- The intersection number of two chains with disjoint supports is zero. -/
theorem intersectionNumber_eq_zero {p : ℕ} {c : Chain M p} {c' : Chain M q}
    (h : Disjoint (chainSupport c) (chainSupport c')) : intersectionNumber c c' = 0 := by
  classical
  by_cases hφ : ∃ φ : Cochain (M × M) (p + q), IsDiagonalCocycle φ
  · exact ev_cross_eq_zero (isDiagonalCocycle_diagonalCocycle hφ).van rfl h
  · rw [intersectionNumber, diagonalCocycle, dite_eq_right hφ, ev_zero]

/-- **Homological embeddings from families of highly connected sets.** Let `U` be a monotone map
from the finite sets of vertices to the subsets of `M` such that disjoint nonempty sets have
disjoint images, and such that the reduced homology modulo two of `U s` vanishes in the degrees
below `k` for all nonempty `s` with at most `k + 1` elements. Then the complete complex of dimension
`k` on the vertices has a homological `ℤ/2`-embedding in `M`. -/
theorem exists_isHomologicalEmbedding (U : Finset V → Set M) (hU : ∀ s t, s ⊆ t → U s ⊆ U t)
    (hk : ∀ s : Finset V, s.Nonempty → s.card ≤ k + 1 → HomologyConnGE (ZMod 2) (U s) ((k : ℤ) - 1))
    (hd : ∀ s t : Finset V, s.Nonempty → t.Nonempty → Disjoint s t → Disjoint (U s) (U t)) :
    ∃ a : ∀ q, Finset V → Chain M q,
      IsHomologicalEmbedding ((⊤ : PreAbstractSimplicialComplex V).skeleton k) k a := by
  have hx : ∀ v, ∃ x, x ∈ U {v} := fun v => by
    obtain ⟨x⟩ := (hk {v} (Finset.singleton_nonempty v) (by simp)).1 (by omega)
    exact ⟨x, x.2⟩
  choose x hx using hx
  obtain ⟨a, h0, hs, hb⟩ := exists_chain_family U hU x hx hk
  have hdis : ∀ p q, ∀ s ∈ ((⊤ : PreAbstractSimplicialComplex V).skeleton k).faces,
      ∀ t ∈ ((⊤ : PreAbstractSimplicialComplex V).skeleton k).faces, s.card = p + 1 →
      t.card = q + 1 → Disjoint s t → Disjoint (chainSupport (a p s)) (chainSupport (a q t)) := by
    intro p q s hsK t htK hsc htc hst
    have h1 : s.card ≤ k + 1 := (PreAbstractSimplicialComplex.mem_skeleton.1 hsK).2
    have h2 : t.card ≤ k + 1 := (PreAbstractSimplicialComplex.mem_skeleton.1 htK).2
    exact (hd s t (Finset.card_pos.1 (by omega)) (Finset.card_pos.1 (by omega)) hst).mono
      (chainSupport_subset_iff.2 (hs p (by omega) s hsc))
      (chainSupport_subset_iff.2 (hs q (by omega) t htc))
  refine ⟨a, ⟨fun q s hsK hc => ?_, fun v _ => ?_, fun p q s hsK t htK hsc htc hst _ =>
    hdis p q s hsK t htK hsc htc hst, fun s hsK t htK hsc htc hst =>
    intersectionNumber_eq_zero (hdis k k s hsK t htK hsc htc hst)⟩⟩
  · have h1 : s.card ≤ k + 1 := (PreAbstractSimplicialComplex.mem_skeleton.1 hsK).2
    exact hb q (by omega) s hc
  · rw [h0, augm, ev_simplexChain]

end TopComb.Heawood
