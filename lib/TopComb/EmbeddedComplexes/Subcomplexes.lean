module

public import TopComb.EmbeddedComplexes.Contraction
public import TopComb.StellarMoves.PLManifold

/-!
# Subcomplexes of combinatorial spheres and manifolds

Being isomorphic to a subcomplex of a combinatorial sphere is a property of the piecewise linear
homeomorphism type of a finite simplicial complex. No subdivision is needed: if a complex `T` is
piecewise linearly homeomorphic to a subcomplex of a combinatorial `m`-sphere, then `T` itself is
isomorphic to a subcomplex of a combinatorial `m`-sphere (K. Adiprasito and Z. Patáková).

By Alexander's theorem it suffices to consider a complex `T` and its stellar subdivision `T'` at a
face `σ` with the new vertex `a`.

* If `T` is a subcomplex of the closed manifold `M`, then `T'` is a subcomplex of the stellar
  subdivision of `M` at `σ`.
* If `T'` is a subcomplex of `M`, choose a vertex `x` of `σ`. After stellar subdivisions of `M` at
  faces that do not belong to `T'`, every common face of the links of `a` and `x` is a face of the
  link of the edge `ax` (`exists_linkCondition`). Then the contraction of the edge `ax` to `x` is a
  closed manifold of the same type, and it contains `T`.

## Main declarations

* `TopComb.EmbeddedComplexes.IsSphereSubcomplex T m`: the complex `T` is isomorphic to a subcomplex
  of a combinatorial `m`-sphere.
* `TopComb.EmbeddedComplexes.isSphereSubcomplex_of_plHomeomorphic_of_le`,
  `TopComb.EmbeddedComplexes.isSphereSubcomplex_iff_of_plHomeomorphic`: **invariance under piecewise
  linear homeomorphisms**.
* `TopComb.EmbeddedComplexes.exists_isClosedManifold_of_plHomeomorphic`: the same for subcomplexes
  of a closed combinatorial manifold `M`; the new manifold is piecewise linearly homeomorphic to
  `M`.

## References

* K. Adiprasito, Z. Patáková, *A higher-dimensional version of Fáry's theorem*, arXiv:2404.12265,
  Theorem 2. The proof there also uses contractions of edges, with subcomplexes that are strongly
  induced; here the link condition is restored before each contraction.
* E. Nevo, *Higher minors and Van Kampen's obstruction*, arXiv:math/0602531.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TopComb.StellarMoves

namespace TopComb.EmbeddedComplexes

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {T T' J M : PreAbstractSimplicialComplex ι}
  {σ τ : Finset ι} {a v w x : ι} {m n : ℕ}

/-! ### The link condition -/

theorem le_stellarSubdivision_of_notMem (hT : T ≤ J) (hσ : σ ∉ T) (hσn : σ.Nonempty)
    (hw : ({w} : Finset ι) ∉ J) : T ≤ stellarSubdivision J σ w := fun _ hτ =>
  mem_stellarSubdivision_iff.2 (.inl ⟨notMem_of_singleton_notMem hw (hT hτ), hT hτ, fun h =>
    hσ (mem_of_subset hτ h hσn)⟩)

omit [DecidableEq ι] in
theorem finite_vertices (hJ : J.faces.Finite) : {x | ({x} : Finset ι) ∈ J}.Finite :=
  Set.Finite.of_finite_image (hJ.subset (by rintro _ ⟨v, hv, rfl⟩; exact hv))
    fun _ _ _ _ h => singleton_injective h

/-- Stellar subdivisions at faces that do not belong to `T` make `T` an induced subcomplex. -/
theorem exists_induced [Infinite ι] (hJ : J.faces.Finite) (hT : T ≤ J) :
    ∃ J', StellarEquivalent J J' ∧ T ≤ J' ∧
      ∀ ρ ∈ J', (∀ x ∈ ρ, ({x} : Finset ι) ∈ T) → ρ ∈ T := by
  induction hn : {ρ | ρ ∈ J ∧ (∀ x ∈ ρ, ({x} : Finset ι) ∈ T) ∧ ρ ∉ T}.ncard
    using Nat.strong_induction_on generalizing J with
  | _ n ih =>
    by_cases h : ∀ ρ ∈ J, (∀ x ∈ ρ, ({x} : Finset ι) ∈ T) → ρ ∈ T
    · exact ⟨J, .refl _, hT, h⟩
    push Not at h
    obtain ⟨ρ, hρ, hρT, hρ'⟩ := h
    obtain ⟨w, -, hw⟩ := exists_fresh_vertex hJ ∅
    have h1 := stellarEquivalent_stellarSubdivision hρ hw
    have h2 := le_stellarSubdivision_of_notMem hT hρ' (nonempty_of_mem hρ) hw
    have h3 : {τ | τ ∈ stellarSubdivision J ρ w ∧ (∀ x ∈ τ, ({x} : Finset ι) ∈ T) ∧ τ ∉ T} ⊂
        {τ | τ ∈ J ∧ (∀ x ∈ τ, ({x} : Finset ι) ∈ T) ∧ τ ∉ T} := by
      refine (Set.ssubset_iff_of_subset ?_).2 ⟨ρ, ⟨hρ, hρT, hρ'⟩, fun h => ?_⟩
      · rintro τ ⟨h4, h5, h6⟩
        have h7 : w ∉ τ := fun h => hw (hT (h5 w h))
        exact ⟨((mem_stellarSubdivision_iff_of_notMem h7).1 h4).1, h5, h6⟩
      · have h7 : w ∉ ρ := fun h => hw (hT (hρT w h))
        exact ((mem_stellarSubdivision_iff_of_notMem h7).1 h.1).2 Subset.rfl
    obtain ⟨J', h4, h5⟩ := ih _ (hn ▸ Set.ncard_lt_ncard h3 (hJ.subset fun τ h => h.1))
      (h1.finite_faces_iff.1 hJ) h2 rfl
    exact ⟨J', h1.trans h4, h5⟩

/-- Let `w` be the new vertex of the stellar subdivision at the edge `ay`. If `ρ ∪ a` and `ρ ∪ v`
are faces after the subdivision, but `ρ ∪ {a, v}` is not, then the same holds before the
subdivision, and `ρ` does not contain `w` and `y`. For, if `w ∈ ρ`, then `y ∉ ρ`, and
`(ρ ∖ w) ∪ {a, v, y}` is a face before the subdivision. -/
theorem linkCondition_stellarSubdivision {y : ι} {ρ : Finset ι} (hya : y ≠ a) (hyv : y ≠ v)
    (hwa : w ≠ a) (hwv : w ≠ v) (hwy : w ≠ y)
    (h1 : insert a ρ ∈ stellarSubdivision J {a, y} w)
    (h2 : insert v ρ ∈ stellarSubdivision J {a, y} w)
    (h3 : insert a (insert v ρ) ∉ stellarSubdivision J {a, y} w) :
    y ∉ ρ ∧ insert a ρ ∈ J ∧ insert v ρ ∈ J ∧ insert a (insert v ρ) ∉ J := by
  rw [mem_stellarSubdivision_iff, insert_subset_iff, singleton_subset_iff, insert_subset_iff,
    singleton_subset_iff] at h1 h2 h3
  by_cases hw : w ∈ ρ
  · refine absurd (.inr ⟨by simp [hw], ?_, ?_⟩) h3
    · have h4 : y ∉ ρ := by
        intro h
        rcases h1 with h1 | h1
        · exact h1.1 (by simp [hw])
        · exact h1.2.1 (by simp [hwa.symm, hwy.symm, h])
      simp [hya, hyv, h4]
    · have h4 : (insert v ρ).erase w ∪ {a, y} ∈ J :=
        h2.elim (fun h => absurd (by simp [hw]) h.1) (·.2.2)
      convert h4 using 1
      rw [erase_insert_of_ne hwa.symm, insert_union, insert_eq_of_mem (by simp)]
  · have h4 := (h1.resolve_right fun h => hw (by simpa [hwa] using h.1)).2
    have h5 := (h2.resolve_right fun h => hw (by simpa [hwv] using h.1)).2
    have h6 : y ∉ ρ := fun h => h4.2 (by simp [h])
    exact ⟨h6, h4.1, h5.1, fun h => h3 (.inl ⟨by simp [hwa, hwv, hw], h, by simp [hya, hyv, h6]⟩)⟩

/-- Let `av` be an edge of the subcomplex `T` of `J`, and let every common face of the links of `a`
and `v` in `T` be a face of the link of `av` in `T`. Stellar subdivisions of `J` at faces that do
not belong to `T` give a complex with this property.

The subdivisions are first those of `exists_induced`, and then at edges `ay` with `y ∉ T`. -/
theorem exists_linkCondition [Infinite ι] (hJ : J.faces.Finite) (hT : T ≤ J)
    (ha : ({a} : Finset ι) ∈ T) (hv : ({v} : Finset ι) ∈ T)
    (hl : ∀ τ, insert a τ ∈ T → insert v τ ∈ T → insert a (insert v τ) ∈ T) :
    ∃ J', StellarEquivalent J J' ∧ T ≤ J' ∧
      ∀ τ, insert a τ ∈ J' → insert v τ ∈ J' → insert a (insert v τ) ∈ J' := by
  obtain ⟨J₀, h0, hT0, hind⟩ := exists_induced hJ hT
  have hJ0 := h0.finite_faces_iff.1 hJ
  suffices ∃ J', StellarEquivalent J₀ J' ∧ T ≤ J' ∧
      ∀ τ, insert a τ ∈ J' → insert v τ ∈ J' → insert a (insert v τ) ∈ J' by
    obtain ⟨J', h1, h2⟩ := this
    exact ⟨J', h0.trans h1, h2⟩
  clear h0 hT hJ
  induction hn : {y | ({y} : Finset ι) ∉ T ∧ ∃ τ, y ∈ τ ∧ insert a τ ∈ J₀ ∧ insert v τ ∈ J₀ ∧
    insert a (insert v τ) ∉ J₀}.ncard using Nat.strong_induction_on generalizing J₀ with
  | _ n ih =>
    by_cases h : ∀ τ, insert a τ ∈ J₀ → insert v τ ∈ J₀ → insert a (insert v τ) ∈ J₀
    · exact ⟨J₀, .refl _, hT0, h⟩
    push Not at h
    obtain ⟨τ, h1, h2, h3⟩ := h
    obtain ⟨y, hy, hyT⟩ : ∃ y ∈ τ, ({y} : Finset ι) ∉ T := by
      by_contra! hτ
      refine h3 (hT0 (hl τ (hind _ h1 ?_) (hind _ h2 ?_)))
      · exact forall_mem_insert _ _ _ |>.2 ⟨ha, hτ⟩
      · exact forall_mem_insert _ _ _ |>.2 ⟨hv, hτ⟩
    obtain ⟨w, -, hw⟩ := exists_fresh_vertex hJ0 ∅
    have hay : ({a, y} : Finset ι) ∈ J₀ :=
      mem_of_subset h1 (insert_subset_insert _ (singleton_subset_iff.2 hy)) (insert_nonempty _ _)
    have hayT : ({a, y} : Finset ι) ∉ T := fun h =>
      hyT (mem_of_subset h (by simp) (singleton_nonempty y))
    have h4 := stellarEquivalent_stellarSubdivision hay hw
    have h5 := le_stellarSubdivision_of_notMem hT0 hayT (insert_nonempty _ _) hw
    have h6 : ∀ {ρ}, _ → _ → _ → _ := fun {ρ} => linkCondition_stellarSubdivision (J := J₀) (ρ := ρ)
      (a := a) (v := v) (y := y) (w := w) (fun h => hyT (h ▸ ha)) (fun h => hyT (h ▸ hv))
      (fun h => hw (h ▸ hT0 ha)) (fun h => hw (h ▸ hT0 hv))
      (fun h => hw (h ▸ mem_of_subset hay (by simp) (singleton_nonempty y)))
    have h7 := h4.finite_faces_iff.1 hJ0
    have h8 : ∀ ρ ∈ stellarSubdivision J₀ {a, y} w, (∀ x ∈ ρ, ({x} : Finset ι) ∈ T) → ρ ∈ T :=
      fun ρ hρ hρT => hind ρ ((mem_stellarSubdivision_iff_of_notMem
        fun h => hw (hT0 (hρT w h))).1 hρ).1 hρT
    generalize stellarSubdivision J₀ {a, y} w = J₁ at h4 h5 h6 h7 h8
    have h9 : {y' | ({y'} : Finset ι) ∉ T ∧ ∃ τ, y' ∈ τ ∧ insert a τ ∈ J₁ ∧ insert v τ ∈ J₁ ∧
          insert a (insert v τ) ∉ J₁} ⊂
        {y' | ({y'} : Finset ι) ∉ T ∧ ∃ τ, y' ∈ τ ∧ insert a τ ∈ J₀ ∧ insert v τ ∈ J₀ ∧
          insert a (insert v τ) ∉ J₀} := by
      refine (Set.ssubset_iff_of_subset ?_).2 ⟨y, ⟨hyT, τ, hy, h1, h2, h3⟩, ?_⟩
      · rintro y' ⟨h10, ρ, h11, h12, h13, h14⟩
        exact ⟨h10, ρ, h11, (h6 h12 h13 h14).2⟩
      · rintro ⟨-, ρ, h11, h12, h13, h14⟩
        exact (h6 h12 h13 h14).1 h11
    have h10 : {y' | ({y'} : Finset ι) ∉ T ∧ ∃ τ, y' ∈ τ ∧ insert a τ ∈ J₀ ∧ insert v τ ∈ J₀ ∧
          insert a (insert v τ) ∉ J₀}.Finite := by
      refine (finite_vertices hJ0).subset ?_
      rintro y' ⟨-, ρ, h9, h10, -⟩
      exact mem_of_subset h10 (singleton_subset_iff.2 (mem_insert_of_mem h9)) (singleton_nonempty _)
    obtain ⟨J', h11, h12⟩ := ih _ (hn ▸ Set.ncard_lt_ncard h9 h10) J₁ h5 h8 h7 rfl
    exact ⟨J', h4.trans h11, h12⟩

/-! ### The two steps -/

/-- If `T` is a subcomplex of `J`, a stellar subdivision of `T` is a subcomplex of a complex that is
stellar equivalent to `J` up to relabeling. -/
theorem exists_stellarSubdivision_le [Infinite ι] (hJ : J.faces.Finite) (hT : T ≤ J) (hσ : σ ∈ T)
    (ha : ({a} : Finset ι) ∉ T) :
    ∃ J', StellarEquivalentUpToRelabeling J J' ∧ stellarSubdivision T σ a ≤ J' := by
  obtain ⟨w, hw', hw⟩ := exists_fresh_vertex hJ {a}
  have hinj := (Equiv.swap a w).injective
  have h1 : T.map (Equiv.swap a w) = T := by
    refine (map_congr (g := id) fun y hy => ?_).trans PreAbstractSimplicialComplex.map_id
    exact Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hy)) fun h => hw (hT (h ▸ hy))
  have h2 : T ≤ J.map (Equiv.swap a w) := h1 ▸ map_mono_complex _ hT
  have h3 : ({a} : Finset ι) ∉ J.map (Equiv.swap a w) := by
    rw [singleton_mem_map_iff]
    rintro ⟨y, hy, hya⟩
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hya
    exact hw (hya ▸ hy)
  exact ⟨stellarSubdivision (J.map (Equiv.swap a w)) σ a,
    (stellarEquivalentUpToRelabeling_map_self hinj).trans
      (stellarEquivalent_stellarSubdivision (h2 hσ) h3).stellarEquivalentUpToRelabeling,
    stellarSubdivision_mono h2⟩

/-- If a stellar subdivision of `T` is a subcomplex of a closed combinatorial manifold `M`, then `T`
is a subcomplex of a complex that is stellar equivalent to `M` up to relabeling. -/
theorem exists_le_of_stellarSubdivision_le [Infinite ι] (hM : IsClosedManifold M m) (hσ : σ ∈ T)
    (ha : ({a} : Finset ι) ∉ T) (hT : stellarSubdivision T σ a ≤ M) :
    ∃ M', StellarEquivalentUpToRelabeling M M' ∧ T ≤ M' := by
  obtain ⟨x, hx⟩ := nonempty_of_mem hσ
  have haσ : a ∉ σ := notMem_of_singleton_notMem ha hσ
  have hax : a ≠ x := fun h => haσ (h ▸ hx)
  have hxT : ({x} : Finset ι) ∈ T := mem_of_subset hσ (singleton_subset_iff.2 hx)
    (singleton_nonempty x)
  by_cases hσx : σ = {x}
  · subst hσx
    rw [stellarSubdivision_singleton_eq_map_swap hσ ha] at hT
    refine ⟨M.map (Equiv.swap x a), stellarEquivalentUpToRelabeling_map_self
      (Equiv.swap x a).injective, ?_⟩
    have h1 := map_mono_complex (Equiv.swap x a) hT
    rw [PreAbstractSimplicialComplex.map_map] at h1
    have h2 : (⇑(Equiv.swap x a) ∘ ⇑(Equiv.swap x a)) = id := by
      funext y; simp
    rwa [h2, PreAbstractSimplicialComplex.map_id] at h1
  have hσx' : ¬ σ ⊆ {x} := fun h => hσx ((subset_singleton_iff.1 h).resolve_left
    (nonempty_of_mem hσ).ne_empty)
  have hsub : ∀ {ρ : Finset ι}, a ∉ ρ → (ρ ∈ stellarSubdivision T σ a ↔ ρ ∈ T ∧ ¬ σ ⊆ ρ) :=
    fun h => mem_stellarSubdivision_iff_of_notMem h
  obtain ⟨J, h1, h2, h3⟩ := exists_linkCondition (a := a) (v := x) hM.finite_faces hT
    (singleton_mem_stellarSubdivision_iff.2 hσ) ((hsub (by simpa using hax)).2 ⟨hxT, hσx'⟩)
    (fun ρ h4 h5 => by
      by_cases haρ : a ∈ ρ
      · rwa [insert_comm, insert_eq_of_mem haρ]
      have h6 : a ∉ insert x ρ := by simp [hax, haρ]
      rw [insert_mem_stellarSubdivision_iff haρ] at h4
      rw [insert_mem_stellarSubdivision_iff h6]
      refine ⟨((hsub h6).1 h5).2, ?_⟩
      rw [insert_union, insert_eq_of_mem (mem_union_right _ hx)]
      exact h4.2)
  have hJ := (isClosedManifold_iff_of_stellarEquivalent h1).1 hM
  have h4 := isClosedManifold_edgeContraction hJ hax (h2 (show _ ∈ stellarSubdivision T σ a by
      rw [insert_mem_stellarSubdivision_iff (by simpa using hax)]
      exact ⟨hσx', by rwa [singleton_union, insert_eq_of_mem hx]⟩)) (fun ρ h5 h6 => by
    rw [mem_link, disjoint_singleton_right, union_comm, singleton_union] at h5 h6
    have h7 := h3 ρ h5.2.2 h6.2.2
    refine mem_link.2 ⟨h5.1, ?_, ?_⟩
    · rw [disjoint_insert_right, disjoint_singleton_right]
      exact ⟨h5.2.1, h6.2.1⟩
    · rwa [union_comm, insert_union, singleton_union])
  refine ⟨_, h1.stellarEquivalentUpToRelabeling.trans h4.2, fun ρ hρ => ?_⟩
  have haρ := notMem_of_singleton_notMem ha hρ
  refine (mem_edgeContraction_iff hax).2 ⟨haρ, ?_⟩
  by_cases h5 : σ ⊆ ρ
  · refine .inr ⟨h5 hx, h2 (show _ ∈ stellarSubdivision T σ a from ?_)⟩
    rw [insert_mem_stellarSubdivision_iff fun h => haρ (mem_of_mem_erase h)]
    refine ⟨fun h => notMem_erase x ρ (h hx), ?_⟩
    have : ρ.erase x ∪ σ = ρ := by
      refine subset_antisymm (union_subset (erase_subset _ _) h5) fun y hy => ?_
      by_cases hyx : y = x
      · exact mem_union_right _ (hyx ▸ hx)
      · exact mem_union_left _ (mem_erase.2 ⟨hyx, hy⟩)
    rwa [this]
  · exact .inl (h2 ((hsub haρ).2 ⟨hρ, h5⟩))

/-- Let `T` and `T'` be stellar equivalent. If `T` is a subcomplex of a closed combinatorial
manifold `M`, then `T'` is a subcomplex of a complex that is stellar equivalent to `M` up to
relabeling. -/
theorem exists_le_of_stellarEquivalent [Infinite ι] (h : StellarEquivalent T T')
    (hM : IsClosedManifold M m) (hT : T ≤ M) :
    ∃ M', StellarEquivalentUpToRelabeling M M' ∧ T' ≤ M' := by
  have key : (∀ M, IsClosedManifold M m → T ≤ M →
      ∃ M', StellarEquivalentUpToRelabeling M M' ∧ T' ≤ M') ∧
      ∀ M, IsClosedManifold M m → T' ≤ M →
        ∃ M', StellarEquivalentUpToRelabeling M M' ∧ T ≤ M' := by
    clear hT
    induction h using StellarEquivalent.induction with
    | rel A B h =>
      obtain ⟨σ, a, hσ, ha, rfl⟩ := isStellarMove_iff.1 h
      exact ⟨fun M hM h => exists_stellarSubdivision_le hM.finite_faces h hσ ha,
        fun M hM h => exists_le_of_stellarSubdivision_le hM hσ ha h⟩
    | refl A => exact ⟨fun M _ h => ⟨M, .refl _, h⟩, fun M _ h => ⟨M, .refl _, h⟩⟩
    | symm A B _ ih => exact ih.symm
    | trans A B C _ _ ih1 ih2 =>
      have h : ∀ {A B C : PreAbstractSimplicialComplex ι},
          (∀ M, IsClosedManifold M m → A ≤ M →
            ∃ M', StellarEquivalentUpToRelabeling M M' ∧ B ≤ M') →
          (∀ M, IsClosedManifold M m → B ≤ M →
            ∃ M', StellarEquivalentUpToRelabeling M M' ∧ C ≤ M') →
          ∀ M, IsClosedManifold M m → A ≤ M →
            ∃ M', StellarEquivalentUpToRelabeling M M' ∧ C ≤ M' := by
        intro A B C h1 h2 M hM h
        obtain ⟨M₁, h3, h4⟩ := h1 M hM h
        obtain ⟨M₂, h5, h6⟩ := h2 M₁
          ((isClosedManifold_iff_of_stellarEquivalentUpToRelabeling h3).1 hM) h4
        exact ⟨M₂, h3.trans h5, h6⟩
      exact ⟨h ih1.1 ih2.1, h ih2.2 ih1.2⟩
  exact key.1 M hM hT

/-! ### Piecewise linear homeomorphisms -/

section PL

variable {T : PreAbstractSimplicialComplex ι} {M T' : PreAbstractSimplicialComplex κ} {f : ι → κ}

/-- If the image of `T` under a relabeling is a subcomplex of a finite complex `M`, then `T` is a
subcomplex of a relabeling of `M` on the disjoint union of the vertex type of `T` and `ℕ`. -/
theorem exists_map_inl_le (hM : M.faces.Finite) (hf : {x | ({x} : Finset ι) ∈ T}.InjOn f)
    (h : T.map f ≤ M) : ∃ g : κ → ι ⊕ ℕ, {x | ({x} : Finset κ) ∈ M}.InjOn g ∧
      T.map Sum.inl ≤ M.map g := by
  classical
  obtain ⟨n, hn⟩ := Set.countable_iff_exists_injOn.1 (finite_vertices hM).countable
  let g : κ → ι ⊕ ℕ := fun y =>
    if h : ∃ x, ({x} : Finset ι) ∈ T ∧ f x = y then .inl h.choose else .inr (n y)
  have h1 : ∀ x, ({x} : Finset ι) ∈ T → g (f x) = .inl x := fun x hx => by
    have h : ∃ x', ({x'} : Finset ι) ∈ T ∧ f x' = f x := ⟨x, hx, rfl⟩
    simp only [g, dite_eq_left h]
    rw [hf h.choose_spec.1 hx h.choose_spec.2]
  have h2 : ∀ y, (¬ ∃ x, ({x} : Finset ι) ∈ T ∧ f x = y) → g y = .inr (n y) := fun y h => by
    simp only [g, dite_eq_right h]
  refine ⟨g, fun y hy z hz hyz => ?_, ?_⟩
  · by_cases h3 : ∃ x, ({x} : Finset ι) ∈ T ∧ f x = y <;>
      by_cases h4 : ∃ x, ({x} : Finset ι) ∈ T ∧ f x = z
    · obtain ⟨x, hx, rfl⟩ := h3
      obtain ⟨x', hx', rfl⟩ := h4
      rw [h1 x hx, h1 x' hx'] at hyz
      rw [Sum.inl_injective hyz]
    · obtain ⟨x, hx, rfl⟩ := h3
      rw [h1 x hx, h2 z h4] at hyz
      simp at hyz
    · obtain ⟨x', hx', rfl⟩ := h4
      rw [h2 y h3, h1 x' hx'] at hyz
      simp at hyz
    · rw [h2 y h3, h2 z h4] at hyz
      exact hn hy hz (Sum.inr_injective hyz)
  · have h3 := map_mono_complex g h
    rw [PreAbstractSimplicialComplex.map_map] at h3
    rwa [map_congr (g := g ∘ f) fun x hx => (h1 x hx).symm]

/-- **Subcomplexes of closed manifolds up to piecewise linear homeomorphism.** Let `M` be a closed
combinatorial manifold and `T'` a subcomplex of `M`. If the finite complex `T` is piecewise linearly
homeomorphic to `T'`, then `T` is a subcomplex of a closed combinatorial manifold that is piecewise
linearly homeomorphic to `M`. No subdivision of `T` is needed.

This is the form for closed manifolds of Theorem 2 of K. Adiprasito and Z. Patáková, *A
higher-dimensional version of Fáry's theorem*, arXiv:2404.12265. -/
theorem exists_isClosedManifold_of_plHomeomorphic (hT : T.faces.Finite) (h : PLHomeomorphic T T')
    (hM : IsClosedManifold M m) (hT' : T' ≤ M) :
    ∃ N : PreAbstractSimplicialComplex (ι ⊕ ℕ), IsClosedManifold N m ∧ PLHomeomorphic M N ∧
      T.map Sum.inl ≤ N := by
  have hfT' : T'.faces.Finite := hM.finite_faces.subset hT'
  have i1 : Function.Injective (Sum.inl ∘ Sum.inl : ι → (ι ⊕ κ) ⊕ ℕ) :=
    Sum.inl_injective.comp Sum.inl_injective
  have i2 : Function.Injective (Sum.inl ∘ Sum.inr : κ → (ι ⊕ κ) ⊕ ℕ) :=
    Sum.inl_injective.comp Sum.inr_injective
  obtain ⟨f, g, h1⟩ := ((sameStellarType_iff_of_injOn hT hfT' i1.injOn i2.injOn).1
    ((sameStellarType_iff_plHomeomorphic hT hfT').2 h)).exists_stellarEquivalent_map
  rw [PreAbstractSimplicialComplex.map_map, PreAbstractSimplicialComplex.map_map] at h1
  have i3 := g.injective.comp i2
  have hM1 := (isClosedManifold_map_iff (n := m) i3).2 hM
  obtain ⟨M₁, h2, h3⟩ := exists_le_of_stellarEquivalent h1.symm hM1 (map_mono_complex _ hT')
  have hM2 := (isClosedManifold_iff_of_stellarEquivalentUpToRelabeling h2).1 hM1
  obtain ⟨g', h4, h5⟩ := exists_map_inl_le hM2.finite_faces (f.injective.comp i1).injOn h3
  refine ⟨_, (isClosedManifold_map_iff_of_injOn h4).2 hM2, ?_, h5⟩
  exact ((PLHomeomorphic.relabeling M ⟨_, i3⟩).trans h2.plHomeomorphic).trans
    (sameStellarType_map hM2.finite_faces h4).plHomeomorphic

/-- The complex `T` is isomorphic to a **subcomplex of a combinatorial `m`-sphere**. The vertices of
the sphere are taken from the disjoint union of the vertex type of `T` and `ℕ`, and `T` is included
by `Sum.inl`; see `isSphereSubcomplex_of_map_le` and `IsSphereSubcomplex.exists_nat` for other
vertex types. -/
def IsSphereSubcomplex (T : PreAbstractSimplicialComplex ι) (m : ℕ) : Prop :=
  ∃ S : PreAbstractSimplicialComplex (ι ⊕ ℕ), IsCombinatorialSphere S m ∧ T.map Sum.inl ≤ S

/-- The property `IsSphereSubcomplex` can be tested on every vertex type: a map that is injective on
the vertices of `T` and maps `T` to a combinatorial sphere suffices. -/
theorem isSphereSubcomplex_of_map_le (hM : IsCombinatorialSphere M m)
    (hf : {x | ({x} : Finset ι) ∈ T}.InjOn f) (h : T.map f ≤ M) : IsSphereSubcomplex T m := by
  obtain ⟨g, h1, h2⟩ := exists_map_inl_le hM.finite_faces hf h
  exact ⟨_, (isCombinatorialSphere_iff_of_plHomeomorphic hM.finite_faces
    (finite_faces_map hM.finite_faces g)
    (sameStellarType_map hM.finite_faces h1).plHomeomorphic).1 hM, h2⟩

theorem isSphereSubcomplex_of_le {S : PreAbstractSimplicialComplex ι}
    (hS : IsCombinatorialSphere S m) (h : T ≤ S) : IsSphereSubcomplex T m :=
  isSphereSubcomplex_of_map_le hS (Set.injOn_id _)
    (by rwa [PreAbstractSimplicialComplex.map_id])

theorem IsSphereSubcomplex.finite_faces (h : IsSphereSubcomplex T m) : T.faces.Finite := by
  obtain ⟨S, hS, h⟩ := h
  exact (finite_faces_map_iff_of_injective _ Sum.inl_injective).1 (hS.finite_faces.subset h)

/-- The combinatorial sphere can be chosen with natural numbers as vertices. -/
theorem IsSphereSubcomplex.exists_nat (h : IsSphereSubcomplex T m) :
    ∃ (S : PreAbstractSimplicialComplex ℕ) (f : ι → ℕ), IsCombinatorialSphere S m ∧
      {x | ({x} : Finset ι) ∈ T}.InjOn f ∧ T.map f ≤ S := by
  obtain ⟨S, hS, h⟩ := h
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_injOn.1 (finite_vertices hS.finite_faces).countable
  refine ⟨S.map g, g ∘ Sum.inl, (isCombinatorialSphere_iff_of_plHomeomorphic hS.finite_faces
    (finite_faces_map hS.finite_faces g)
    (sameStellarType_map hS.finite_faces hg).plHomeomorphic).1 hS, fun x hx y hy hxy => ?_, ?_⟩
  · exact Sum.inl_injective (hg (h (singleton_mem_map_iff.2 ⟨x, hx, rfl⟩))
      (h (singleton_mem_map_iff.2 ⟨y, hy, rfl⟩)) hxy)
  · rw [← PreAbstractSimplicialComplex.map_map]
    exact map_mono_complex g h

/-- **Subcomplexes of spheres up to piecewise linear homeomorphism.** If the finite complex `T` is
piecewise linearly homeomorphic to a subcomplex `T'` of a combinatorial `m`-sphere, then `T` itself
is isomorphic to a subcomplex of a combinatorial `m`-sphere.

This is the combinatorial part of Theorem 2 of K. Adiprasito and Z. Patáková, *A higher-dimensional
version of Fáry's theorem*, arXiv:2404.12265. -/
theorem isSphereSubcomplex_of_plHomeomorphic_of_le (hT : T.faces.Finite)
    (h : PLHomeomorphic T T') (hM : IsCombinatorialSphere M m) (hT' : T' ≤ M) :
    IsSphereSubcomplex T m := by
  obtain ⟨N, h1, h2, h3⟩ := exists_isClosedManifold_of_plHomeomorphic hT h
    (isClosedManifold_of_isCombinatorialSphere hM) hT'
  exact ⟨N, (isCombinatorialSphere_iff_of_plHomeomorphic hM.finite_faces h1.finite_faces h2).1 hM,
    h3⟩

/-- **Invariance under piecewise linear homeomorphisms**: being isomorphic to a subcomplex of a
combinatorial `m`-sphere depends only on the piecewise linear homeomorphism type (K. Adiprasito and
Z. Patáková, arXiv:2404.12265). -/
theorem isSphereSubcomplex_iff_of_plHomeomorphic (hT : T.faces.Finite) (hT' : T'.faces.Finite)
    (h : PLHomeomorphic T T') : IsSphereSubcomplex T m ↔ IsSphereSubcomplex T' m := by
  constructor
  · rintro ⟨S, hS, h1⟩
    exact isSphereSubcomplex_of_plHomeomorphic_of_le hT'
      (h.symm.trans (PLHomeomorphic.relabeling T ⟨Sum.inl, Sum.inl_injective⟩)) hS h1
  · rintro ⟨S, hS, h1⟩
    exact isSphereSubcomplex_of_plHomeomorphic_of_le hT
      (h.trans (PLHomeomorphic.relabeling T' ⟨Sum.inl, Sum.inl_injective⟩)) hS h1

end PL

end TopComb.EmbeddedComplexes
