module

public import TopComb.Leray.CrossPolytope
public import TopComb.Leray.TopHomology

@[expose] public section

/-!
# Simplicial maps, retracts and boundaries of cross-polytopes

* `TopComb.SetChain.bd_chainMap_apply`: the chain map of a vertex map, which may identify vertices,
  commutes with the boundary.
* `TopComb.Leray.exists_leftInverse_redHom_of_retraction`: if a vertex map is a simplicial
  retraction of the complex `S` to the subcomplex `T`, then `H̃_d(T; ℤ) → H̃_d(S; ℤ)` has a left
  inverse.
* `TopComb.Leray.exists_int_summand_of_crossPolytope`: if `T` contains the boundary of a
  cross-polytope with `m` pairs of vertices and has no larger faces, then `H̃_{m-1}(T; ℤ)` has `ℤ`
  as a direct summand.
-/

open Finset Finsupp

namespace TopComb.SetChain

variable (R : Type*) [CommRing R] {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The chain map of a vertex map commutes with the boundary. The map need not be injective. -/
theorem bd_chainMap_apply (f : α → β) (c : Finset α →₀ R) :
    bd R (chainMap R f c) = chainMap R f (bd R c) := by
  classical
  suffices h : ∀ s : Finset α,
      bd R (chainMap R f (single s 1)) = chainMap R f (bd R (single s 1)) by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add, hc, hd]
    | single s r =>
      rw [← smul_single_one]
      simp only [map_smul, h s]
  intro s
  induction s using Finset.induction_on with
  | empty => simp [chainMap_single, bd_single_one, bdFace]
  | @insert v t hv ih =>
    have hav : Avoids R v (single t (1 : R)) := fun u hu hvu => by
      rw [single_apply] at hu
      split_ifs at hu with h
      · exact hv (h ▸ hvu)
      · exact hu rfl
    have h1 : bd R (chainMap R f (cone R v (single t 1))) =
        chainMap R f (bd R (cone R v (single t 1))) := by
      rw [chainMap_cone R f hav, bd_cone_eq, ih, bd_cone_eq, map_sub,
        chainMap_cone R f (avoids_bd R hav)]
    rw [cone_single, one_smul, coneFace_of_notMem R hv] at h1
    simp only [map_smul] at h1
    have h2 : sgn R (insert v t) v * sgn R (insert v t) v = 1 := by
      rw [sgn, ← pow_add, ← two_mul, pow_mul]
      simp
    have h3 := congrArg (sgn R (insert v t) v • ·) h1
    simpa only [smul_smul, h2, one_smul] using h3

/-- The chain map of a vertex map that maps faces of `S` to faces of `T` maps chains of `S` to
chains of `T`. -/
theorem supp_chainMap_apply {f : α → β} {S : Set (Finset α)} {T : Set (Finset β)}
    (hST : ∀ s ∈ S, s.image f ∈ T) {m : ℕ} {c : Finset α →₀ R} (hc : supp R S m c) :
    supp R T m (chainMap R f c) := by
  classical
  rw [supp_iff] at hc
  unfold supp
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  obtain ⟨hsS, hsm⟩ := hc s (Finsupp.mem_support_iff.1 hs)
  rw [chainMap_single]
  by_cases h : ((s.sort (· ≤ ·)).map f).Nodup
  · rw [oriented_eq_smul]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (single_mem_supported R _ ?_))
    have h1 : ((s.sort (· ≤ ·)).map f).toFinset = s.image f := by ext; simp
    refine ⟨h1 ▸ hST s hsS, ?_⟩
    rw [List.toFinset_card_of_nodup h, List.length_map, length_sort, hsm]
  · rw [oriented_of_not_nodup R h, smul_zero]
    exact Submodule.zero_mem _

end TopComb.SetChain

namespace TopComb.Leray

open TopComb.SetChain

variable {α : Type*} [LinearOrder α] {S T : Set (Finset α)}

/-- **Simplicial retracts.** Let `f` be a map of the vertices that maps the faces of `S` to faces of
the subcomplex `T` and fixes the vertices of the faces of `T`. Then `H̃_d(T; ℤ) → H̃_d(S; ℤ)` has a
left inverse. -/
theorem exists_leftInverse_redHom_of_retraction (hTS : T ⊆ S) {f : α → α}
    (hf : ∀ s ∈ S, s.image f ∈ T) (hfix : ∀ s ∈ T, ∀ x ∈ s, f x = x) (d : ℕ) :
    ∃ p : RedHom ℤ S d →ₗ[ℤ] RedHom ℤ T d, p ∘ₗ inclusionRedHom hTS d = LinearMap.id := by
  have h1 : boundaries ℤ S d ≤ (boundaries ℤ T d).comap (chainMap ℤ f) := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨chainMap ℤ f c, supp_chainMap_apply ℤ hf hc, bd_chainMap_apply ℤ f c⟩
  have h2 : ∀ z ∈ cycles ℤ S d, chainMap ℤ f z ∈ cycles ℤ T d := fun z hz =>
    ⟨supp_chainMap_apply ℤ hf hz.1, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, bd_chainMap_apply, hz.2, map_zero]⟩
  refine ⟨((boundaries ℤ S d).mapQ (boundaries ℤ T d) (chainMap ℤ f) h1).restrict
    fun x hx => ?_, LinearMap.ext fun x => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨chainMap ℤ f z, h2 z hz, rfl⟩
  · obtain ⟨z, rfl⟩ := homClass_surjective d x
    rw [LinearMap.comp_apply, inclusionRedHom_homClass]
    change homClass ℤ T d ⟨chainMap ℤ f z, h2 _ ⟨supp_mono ℤ hTS z.2.1, z.2.2⟩⟩ = homClass ℤ T d z
    congr 2
    have h3 := (supp_iff ℤ).1 z.2.1
    rw [← Finsupp.sum_single (z : Finset α →₀ ℤ), Finsupp.sum, map_sum]
    refine sum_congr rfl fun s hs => ?_
    have h4 : (s.sort (· ≤ ·)).map f = s.sort (· ≤ ·) := by
      conv_rhs => rw [← List.map_id (s.sort (· ≤ ·))]
      refine List.map_congr_left fun x hx => ?_
      exact hfix s (h3 s (Finsupp.mem_support_iff.1 hs)).1 x ((mem_sort _).1 hx)
    rw [chainMap_single, h4, oriented_sort, smul_single_one]

/-- **The fundamental class of a cross-polytope.** Let `{aᵢ, bᵢ}`, `i < d + 1`, be disjoint pairs of
vertices such that every set with at most one vertex of each pair is a face of `T`, and let the
faces of `T` have at most `d + 1` vertices. Then `H̃_d(T; ℤ)` has `ℤ` as a direct summand. -/
theorem exists_int_summand_of_crossPolytope {a b : ℕ → α} {d : ℕ} (h : PairsDisjoint a b (d + 1))
    (hmem : ∀ s, IsPartialTransversal a b (d + 1) s → s ∈ T) (hcard : ∀ s ∈ T, #s ≤ d + 1) :
    ∃ (i : ℤ →ₗ[ℤ] RedHom ℤ T d) (p : RedHom ℤ T d →ₗ[ℤ] ℤ), p ∘ₗ i = LinearMap.id := by
  classical
  have h1 : crossCycle ℤ a b (d + 1) ∈ cycles ℤ T d := by
    refine ⟨(supp_iff ℤ).2 fun s hs => ?_, bd_crossCycle ℤ a b _⟩
    obtain ⟨h2, h3⟩ := of_crossCycle_ne_zero ℤ h le_rfl hs
    exact ⟨hmem s h3, h2⟩
  let σ : Finset α := (range (d + 1)).image a
  let φ : Finset α → ℤ := fun s => if s = σ then crossCycle ℤ a b (d + 1) σ else 0
  have hφ : IsCocycle T φ d := fun c hc => by
    have hc0 : c = 0 := by
      ext s
      by_contra hne
      have h2 := (supp_iff ℤ).1 hc s hne
      have h3 := hcard s h2.1
      omega
    rw [hc0, map_zero, map_zero]
  have h2 : ∀ c, pair ℤ φ c = c σ * crossCycle ℤ a b (d + 1) σ := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => rw [map_add, hc, hd, Finsupp.add_apply, add_mul]
    | single s r =>
      rw [pair_single, single_apply]
      by_cases hs : s = σ <;> simp [φ, hs]
  refine ⟨LinearMap.toSpanSingleton ℤ _ (homClass ℤ T d ⟨_, h1⟩), RedHom.pairing hφ,
    LinearMap.ext_ring ?_⟩
  rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, RedHom.pairing_homClass, h2]
  rcases crossCycle_apply_image ℤ h le_rfl with h3 | h3 <;> simp [σ, h3]

end TopComb.Leray
