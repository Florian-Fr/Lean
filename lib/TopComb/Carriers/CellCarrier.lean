module

public import TauCeti.Topology.CWComplex.Classical.Cylinder
public import TauCeti.Topology.CWComplex.Classical.Extension

/-!
# The carrier lemma for relative CW complexes

Let `(C, D)` be a relative CW complex and `T` a space. A *carrier* assigns to every cell `e` of `C`
a subset `Φ e` of `T`, such that `Φ e' ⊆ Φ e` if the open cell `e'` meets the frontier of `e`. A map
`f : C → T` is carried by `Φ` if `f` maps every open cell `e` into `Φ e`. The complex may have
infinitely many cells and cells of arbitrarily high dimension.

* `TopComb.Carriers.exists_extension_of_cellCarrier`: if every map from the boundary sphere of a
  cell `e` to `Φ e` is null-homotopic, then a map on `D` that is compatible with `Φ` extends to a
  carried map on `C`.
* `TopComb.Carriers.exists_homotopy_of_cellCarrier`: if, for every `n`-cell `e`, every map from the
  sphere of dimension `n` to `Φ e` is null-homotopic, then two carried maps on `C` are homotopic
  through carried maps. The homotopy extends a given homotopy on `D`.

The second statement is the first one for the cylinder `C × [0, 1]` relative to its ends and
`D × [0, 1]`. With the constant carrier `T` the first statement is the extension lemma
`TauCeti.exists_extension_of_nullhomotopic`. The spheres are the unit spheres of `Fin n → ℝ` with
the maximum norm; for `n = 0` the sphere is empty, and the condition says that `Φ e` is not empty.

The simplicial form, with conditions on the connectivity of the sets `Φ e`, is in
`TopComb.Carriers.SimplicialCarrier`.

## References

* A. T. Lundell, S. Weingram, *The Topology of CW Complexes*, Van Nostrand Reinhold, 1969.
* J. W. Walker, *Homotopy type and Euler characteristic of partially ordered sets*, European J.
  Combin. 2 (1981), 373–384.
-/

@[expose] public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex TauCeti unitInterval

universe u v

namespace TopComb.Carriers

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  {T : Type v} [TopologicalSpace T]

/-- A map on a set of points of `X` is carried by `Φ` on the open cells that meet this set. -/
def CellCarries (Φ : ∀ n, cell C n → Set T) {S : Set X} (f : S → T) : Prop :=
  ∀ n (j : cell C n) (x : S), x.1 ∈ openCell n j → f x ∈ Φ n j

section Extension

variable {Φ : ∀ n, cell C n → Set T}

/-- The step of the induction over the skeleta. -/
private theorem exists_step
    (hmono : ∀ m n (i : cell C m) (j : cell C n), (openCell m i ∩ cellFrontier n j).Nonempty →
      Φ m i ⊆ Φ n j)
    (hnull : ∀ n (j : cell C n) (g : C(sphere (0 : Fin n → ℝ) 1, Φ n j)), g.Nullhomotopic)
    (f : C(D, T)) (hf : ∀ n (j : cell C n) (x : D), x.1 ∈ cellFrontier n j → f x ∈ Φ n j)
    {n : ℕ} (g : C(Unit × (skeletonLT C n : Set X), T))
    (hgD : ∀ x : D, g ((), ⟨x.1, (skeletonLT C n).base_subset x.2⟩) = f x)
    (hg : CellCarries Φ fun x : (skeletonLT C n : Set X) => g ((), x)) :
    ∃ F : C(Unit × (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X), T),
      (∀ x : D, F ((), ⟨x.1, (skeletonLT C _).base_subset x.2⟩) = f x) ∧
      CellCarries Φ (fun x : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) => F ((), x)) ∧
      ∀ z (x : X) (hx : x ∈ (skeletonLT C n : Set X)),
        F (z, ⟨x, skeletonLT_mono (by exact_mod_cast n.le_succ) hx⟩) = g (z, ⟨x, hx⟩) := by
  have hmem : ∀ (j : cell C n) (x : (skeletonLT C n : Set X)), x.1 ∈ cellFrontier n j →
      g ((), x) ∈ Φ n j := by
    intro j x hx
    by_cases hD : x.1 ∈ D
    · have := hgD ⟨x.1, hD⟩
      exact this ▸ hf n j ⟨x.1, hD⟩ hx
    · obtain ⟨m, hm, i, hi⟩ : ∃ m, ∃ _ : m < n, ∃ i : cell C m, x.1 ∈ openCell m i := by
        have h := (RelCWComplex.iUnion_openCell_eq_skeletonLT (C := C) (D := D) n).ge x.2
        rcases h with h | h
        · exact absurd h hD
        · simp only [mem_iUnion] at h
          obtain ⟨m, hm, i, hi⟩ := h
          exact ⟨m, by exact_mod_cast hm, i, hi⟩
      exact hmono m n i j ⟨x.1, hi, hx⟩ (hg m i x hi)
  have hext (j : cell C n) : ∃ K : C(Unit × closedBall (0 : Fin n → ℝ) 1, Φ n j),
      ∀ z (y : closedBall (0 : Fin n → ℝ) 1) (hy : (y : Fin n → ℝ) ∈ sphere 0 1),
        (K (z, y) : T) =
          g (z, ⟨map n j y, cellFrontier_subset_skeletonLT n j ⟨y, hy, rfl⟩⟩) := by
    let h : C(sphere (0 : Fin n → ℝ) 1, Φ n j) :=
      ⟨fun y => ⟨g ((), ⟨map n j y, cellFrontier_subset_skeletonLT n j ⟨y, y.2, rfl⟩⟩),
        hmem j _ ⟨y, y.2, rfl⟩⟩,
        (g.continuous.comp (continuous_const.prodMk
          (((continuousOn n j).comp_continuous continuous_subtype_val
            fun y ↦ sphere_subset_closedBall y.2).subtype_mk _))).subtype_mk _⟩
    obtain ⟨G, hG⟩ := (h.nullhomotopic_iff_exists_extension_closedBall).1 (hnull n j h)
    exact ⟨G.comp ⟨Prod.snd, continuous_snd⟩, fun () y hy ↦ congrArg Subtype.val (hG ⟨y, hy⟩)⟩
  choose K hK using hext
  obtain ⟨F, hF, hFK⟩ := exists_continuousMap_prod_skeletonLT_succ g
    (fun j => (⟨Subtype.val, continuous_subtype_val⟩ : C(Φ n j, T)).comp (K j)) hK
  refine ⟨F, fun x => ?_, fun m i x hx => ?_, hF⟩
  · exact (hF () x.1 ((skeletonLT C n).base_subset x.2)).trans (hgD x)
  · by_cases hxn : x.1 ∈ (skeletonLT C n : Set X)
    · have := hF () x.1 hxn
      change F ((), x) = _ at this
      change F ((), x) ∈ _
      rw [this]
      exact hg m i ⟨x.1, hxn⟩ hx
    · have hm : m = n := by
        rcases lt_trichotomy m n with h | h | h
        · exact absurd (skeletonLT_mono (by exact_mod_cast h)
            (closedCell_subset_skeletonLT m i (openCell_subset_closedCell m i hx))) hxn
        · exact h
        · exact absurd hx ((disjoint_skeletonLT_openCell
            (by exact_mod_cast h)).notMem_of_mem_left x.2)
      subst hm
      obtain ⟨y, hy, hyx⟩ := hx
      have := hFK i () ⟨y, ball_subset_closedBall hy⟩
      have hx' : x = ⟨map m i y, map_mem_skeletonLT_succ i
        (mem_closedBall_zero_iff.1 (ball_subset_closedBall hy))⟩ := Subtype.ext hyx.symm
      change F ((), x) ∈ _
      rw [hx', this]
      exact (K i _).2

/-- **The carrier lemma for relative CW complexes, existence.** Let `(C, D)` be a relative CW
complex, and let `Φ` assign to every cell a subset of `T` such that `Φ e' ⊆ Φ e` if the open cell
`e'` meets the frontier of `e`. Suppose that every map from the boundary sphere of a cell `e` to
`Φ e` is null-homotopic. Then every map `f : D → T` with `f x ∈ Φ e` for the points `x` of `D` in
the frontier of `e` extends to a map `C → T` that maps every open cell `e` into `Φ e`. -/
theorem exists_extension_of_cellCarrier
    (hmono : ∀ m n (i : cell C m) (j : cell C n), (openCell m i ∩ cellFrontier n j).Nonempty →
      Φ m i ⊆ Φ n j)
    (hnull : ∀ n (j : cell C n) (g : C(sphere (0 : Fin n → ℝ) 1, Φ n j)), g.Nullhomotopic)
    (f : C(D, T)) (hf : ∀ n (j : cell C n) (x : D), x.1 ∈ cellFrontier n j → f x ∈ Φ n j) :
    ∃ F : C(C, T), (∀ x : D, F ⟨x, base_subset_complex x.2⟩ = f x) ∧ CellCarries Φ F := by
  let Stage (n : ℕ) : Type _ := {g : C(Unit × (skeletonLT C n : Set X), T) //
    (∀ x : D, g ((), ⟨x.1, (skeletonLT C n).base_subset x.2⟩) = f x) ∧
      CellCarries Φ fun x : (skeletonLT C n : Set X) => g ((), x)}
  have h0 : (skeletonLT C (0 : ℕ) : Set X) = D := skeletonLT_zero_eq_base
  let s0 : Stage 0 := ⟨f.comp ⟨fun p => ⟨p.2.1, h0.le p.2.2⟩, by fun_prop⟩, fun _ => rfl,
    fun n j x hx => absurd hx
      ((disjoint_skeletonLT_openCell (by simp)).notMem_of_mem_left x.2)⟩
  let next (n : ℕ) (s : Stage n) : Stage (n + 1) :=
    ⟨(exists_step hmono hnull f hf s.1 s.2.1 s.2.2).choose,
      (exists_step hmono hnull f hf s.1 s.2.1 s.2.2).choose_spec.1,
      (exists_step hmono hnull f hf s.1 s.2.1 s.2.2).choose_spec.2.1⟩
  let seq : (n : ℕ) → Stage n := fun n => Nat.rec s0 next n
  have key : ∀ (n : ℕ) (z : Unit) (x : X) (hx : x ∈ (skeletonLT C (n : ℕ) : Set X)),
      (seq (n + 1)).1 (z, ⟨x, skeletonLT_mono (by exact_mod_cast n.le_succ) hx⟩) =
        (seq n).1 (z, ⟨x, hx⟩) := fun n =>
    (exists_step hmono hnull f hf (seq n).1 (seq n).2.1 (seq n).2.2).choose_spec.2.2
  have hcast : ∀ j : ℕ, (skeletonLT C ((0 + j : ℕ) : ℕ∞) : Set X) ⊆ skeletonLT C (j : ℕ) :=
    fun j => skeletonLT_mono (by simp)
  obtain ⟨G, hG⟩ := exists_continuousMap_prod_complex_of_skeletonLT (k := 0)
    (fun j => (seq j).1.comp ⟨fun p => (p.1, ⟨p.2.1, hcast j p.2.2⟩), by fun_prop⟩)
    fun j z x hx => key j z x (hcast j hx)
  have hG' : ∀ (n : ℕ) (x : C) (hx : x.1 ∈ (skeletonLT C (n : ℕ) : Set X)),
      G ((), x) = (seq n).1 ((), ⟨x.1, hx⟩) := fun n x hx =>
    hG n () x.1 (skeletonLT_mono (by simp) hx)
  refine ⟨G.comp ⟨fun x => ((), x), by fun_prop⟩, fun x => ?_, fun n j x hx => ?_⟩
  · exact (hG' 0 _ (h0.ge x.2)).trans ((seq 0).2.1 x)
  · have hx' : x.1 ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) :=
      closedCell_subset_skeletonLT n j (openCell_subset_closedCell n j hx)
    change G ((), x) ∈ _
    rw [hG' (n + 1) x hx']
    exact (seq (n + 1)).2.2 n j ⟨x.1, hx'⟩ hx

end Extension

section Homotopy

variable {Φ : ∀ n, cell C n → Set T}

/-- **The carrier lemma for relative CW complexes, uniqueness.** Let `(C, D)` be a relative CW
complex, and let `Φ` assign to every cell a subset of `T` such that `Φ e' ⊆ Φ e` if the open cell
`e'` meets the frontier of `e`. Suppose that for every `n`-cell `e` every map from the sphere of
dimension `n` to `Φ e` is null-homotopic. Let `f₀` and `f₁` be maps on `C` that map every open cell
`e` into `Φ e`, and let `h` be a homotopy between their restrictions to `D` with `h t x ∈ Φ e` for
the points `x` of `D` in the frontier of `e`. Then `h` extends to a homotopy from `f₀` to `f₁` that
maps every open cell `e` into `Φ e` at all times. -/
theorem exists_homotopy_of_cellCarrier
    (hmono : ∀ m n (i : cell C m) (j : cell C n), (openCell m i ∩ cellFrontier n j).Nonempty →
      Φ m i ⊆ Φ n j)
    (hnull : ∀ n (j : cell C n) (g : C(sphere (0 : Fin (n + 1) → ℝ) 1, Φ n j)), g.Nullhomotopic)
    {f₀ f₁ : C(C, T)} (hf₀ : CellCarries Φ f₀) (hf₁ : CellCarries Φ f₁)
    (h : C(I × D, T)) (h₀ : ∀ x : D, h (0, x) = f₀ ⟨x, base_subset_complex x.2⟩)
    (h₁ : ∀ x : D, h (1, x) = f₁ ⟨x, base_subset_complex x.2⟩)
    (hh : ∀ t n (j : cell C n) (x : D), x.1 ∈ cellFrontier n j → h (t, x) ∈ Φ n j) :
    ∃ H : f₀.Homotopy f₁, (∀ t (x : D), H (t, ⟨x, base_subset_complex x.2⟩) = h (t, x)) ∧
      ∀ t, CellCarries Φ fun x : C => H (t, x) := by
  classical
  let _ := relCWComplexCylinder C D
  let Ψ : ∀ n, @cell (X × I) _ (C ×ˢ (univ : Set I)) _ (relCWComplexCylinder C D) n → Set T :=
    fun n => match n with
      | 0 => fun i => (isEmpty_cell_relCWComplexCylinder_zero (C := C) (D := D)).elim i
      | n + 1 => fun i => Φ n (cellCylinderEquiv n i)
  -- the map on the base of the cylinder
  let B : Set (X × I) := C ×ˢ {0, 1} ∪ D ×ˢ univ
  have hBC : ∀ p : B, p.1.1 ∈ C := fun p => p.2.elim (fun q => q.1)
    fun q => base_subset_complex q.1
  let b : B → T := fun p => if hp : p.1.1 ∈ D then h (p.1.2, ⟨p.1.1, hp⟩)
    else if p.1.2 = 0 then f₀ ⟨p.1.1, hBC p⟩ else f₁ ⟨p.1.1, hBC p⟩
  have hbD : ∀ (p : B) (hp : p.1.1 ∈ D), b p = h (p.1.2, ⟨p.1.1, hp⟩) := fun p hp => by
    simp only [b, hp, ↓reduceDIte]
  have hb0 : ∀ p : B, p.1.2 = 0 → b p = f₀ ⟨p.1.1, hBC p⟩ := fun p hp => by
    by_cases hD : p.1.1 ∈ D
    · rw [hbD p hD, hp, h₀]
    · simp only [b, hD, hp, ↓reduceDIte, ↓reduceIte]
  have hb1 : ∀ p : B, p.1.2 = 1 → b p = f₁ ⟨p.1.1, hBC p⟩ := fun p hp => by
    by_cases hD : p.1.1 ∈ D
    · rw [hbD p hD, hp, h₁]
    · simp only [b, hD, hp, ↓reduceDIte, one_ne_zero, ↓reduceIte]
  have hDc : IsClosed D := isClosedBase C
  have hbc : Continuous b := by
    let P : Fin 3 → Set B := ![{p | p.1.2 = 0}, {p | p.1.2 = 1}, {p | p.1.1 ∈ D}]
    have hP : ∀ i, IsClosed (P i) := by
      intro i
      fin_cases i
      · exact isClosed_eq (by fun_prop) continuous_const
      · exact isClosed_eq (by fun_prop) continuous_const
      · exact hDc.preimage (by fun_prop)
    have hU : ⋃ i, P i = univ := eq_univ_of_forall fun p => by
      rcases p.2 with ⟨-, h | h⟩ | ⟨h, -⟩
      · exact mem_iUnion.2 ⟨0, h⟩
      · exact mem_iUnion.2 ⟨1, h⟩
      · exact mem_iUnion.2 ⟨2, h⟩
    refine continuousOn_univ.1 (hU ▸ (locallyFinite_of_finite P).continuousOn_iUnion hP fun i => ?_)
    fin_cases i
    · refine ContinuousOn.congr (f := fun p => f₀ ⟨p.1.1, hBC p⟩)
        (Continuous.continuousOn (by fun_prop)) fun p hp => hb0 p hp
    · refine ContinuousOn.congr (f := fun p => f₁ ⟨p.1.1, hBC p⟩)
        (Continuous.continuousOn (by fun_prop)) fun p hp => hb1 p hp
    · rw [continuousOn_iff_continuous_domRestrict]
      have hq : Continuous fun p : P 2 => ((p.1.1.2, ⟨p.1.1.1, p.2⟩) : I × D) :=
        Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _)
      exact (h.continuous.comp hq).congr fun p => (hbD p.1 p.2).symm
  have hcarr : ∀ (f : C → T), CellCarries Φ f → ∀ n (j : cell C n) (x : C),
      x.1 ∈ closedCell n j → x.1 ∉ D → f x ∈ Φ n j := by
    intro f hf n j x hx hxD
    rw [← cellFrontier_union_openCell_eq_closedCell] at hx
    rcases hx with hx | hx
    · obtain ⟨m, i, hi⟩ : ∃ m, ∃ i : cell C m, x.1 ∈ openCell m i := by
        have h := (RelCWComplex.union_iUnion_openCell_eq_complex (C := C) (D := D)).ge x.2
        rcases h with h | h
        · exact absurd h hxD
        · simpa only [mem_iUnion] using h
      exact hmono m n i j ⟨x.1, hi, hx⟩ (hf m i x hi)
    · exact hf n j x hx
  obtain ⟨F, hFB, hF⟩ := exists_extension_of_cellCarrier (C := C ×ˢ (univ : Set I))
    (D := B) (Φ := Ψ) (by
      rintro (_ | m) (_ | n) i j hij
      · exact (isEmpty_cell_relCWComplexCylinder_zero (C := C) (D := D)).elim i
      · exact (isEmpty_cell_relCWComplexCylinder_zero (C := C) (D := D)).elim i
      · exact (isEmpty_cell_relCWComplexCylinder_zero (C := C) (D := D)).elim j
      · rw [openCell_relCWComplexCylinder, cellFrontier_relCWComplexCylinder] at hij
        obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, hxt⟩ := hij
        rcases hxt with ⟨hx', -⟩ | ⟨-, ht'⟩
        · exact hmono m n _ _ ⟨x, hx, hx'⟩
        · rcases ht' with h | h
          · exact absurd h ht.1.ne'
          · exact absurd h ht.2.ne)
    (by
      rintro (_ | n) j
      · exact (isEmpty_cell_relCWComplexCylinder_zero (C := C) (D := D)).elim j
      · exact hnull n _)
    ⟨b, hbc⟩ (by
      rintro (_ | n) j p hp
      · exact (isEmpty_cell_relCWComplexCylinder_zero (C := C) (D := D)).elim j
      · rw [cellFrontier_relCWComplexCylinder] at hp
        change b p ∈ Φ n _
        have hcl : p.1.1 ∈ closedCell n (cellCylinderEquiv n j) := by
          rcases hp with hp | hp
          · exact cellFrontier_subset_closedCell _ _ hp.1
          · exact hp.1
        by_cases hD : p.1.1 ∈ D
        · rw [hbD p hD]
          refine hh _ n _ ⟨p.1.1, hD⟩ ?_
          rcases hp with hp | hp
          · exact hp.1
          · have := hp.1
            rw [← cellFrontier_union_openCell_eq_closedCell] at this
            exact this.resolve_right fun h' =>
              (disjointBase n (cellCylinderEquiv n j)).notMem_of_mem_left h' hD
        · have ht : p.1.2 = 0 ∨ p.1.2 = 1 := by
            rcases p.2 with hp' | hp'
            · exact hp'.2
            · exact absurd hp'.1 hD
          rcases ht with ht | ht
          · rw [hb0 p ht]
            exact hcarr f₀ hf₀ n _ ⟨p.1.1, hBC p⟩ hcl hD
          · rw [hb1 p ht]
            exact hcarr f₁ hf₁ n _ ⟨p.1.1, hBC p⟩ hcl hD)
  have hFB' : ∀ (t : I) (x : C) (hx : (x.1, t) ∈ B), F ⟨(x.1, t), x.2, mem_univ _⟩ =
      b ⟨(x.1, t), hx⟩ := fun t x hx => hFB ⟨(x.1, t), hx⟩
  refine ⟨{ toFun := fun p => F ⟨(p.2.1, p.1), p.2.2, mem_univ _⟩
            continuous_toFun := F.continuous.comp (by fun_prop)
            map_zero_left := fun x => ?_
            map_one_left := fun x => ?_ }, fun t x => ?_, fun t n j x hx => ?_⟩
  · have hB : (x.1, (0 : I)) ∈ B := Or.inl ⟨x.2, Or.inl rfl⟩
    exact (hFB' 0 x hB).trans (hb0 ⟨_, hB⟩ rfl)
  · have hB : (x.1, (1 : I)) ∈ B := Or.inl ⟨x.2, Or.inr rfl⟩
    exact (hFB' 1 x hB).trans (hb1 ⟨_, hB⟩ rfl)
  · have hB : (x.1, t) ∈ B := Or.inr ⟨x.2, mem_univ _⟩
    exact (hFB' t ⟨x.1, base_subset_complex x.2⟩ hB).trans (hbD ⟨_, hB⟩ x.2)
  · change F ⟨(x.1, t), x.2, mem_univ _⟩ ∈ _
    by_cases ht : t = 0 ∨ t = 1
    · have hB : (x.1, t) ∈ B := Or.inl ⟨x.2, ht⟩
      rw [hFB' t x hB]
      rcases ht with ht | ht
      · rw [hb0 ⟨_, hB⟩ ht]
        exact hf₀ n j x hx
      · rw [hb1 ⟨_, hB⟩ ht]
        exact hf₁ n j x hx
    · push Not at ht
      have h := hF (n + 1) ((cellCylinderEquiv n).symm j) ⟨(x.1, t), x.2, mem_univ _⟩
      change _ → _ ∈ Φ n _ at h
      rw [openCell_relCWComplexCylinder, Equiv.apply_symm_apply] at h
      refine h ?_
      exact ⟨hx, lt_of_le_of_ne t.2.1 fun h => ht.1 h.symm,
        lt_of_le_of_ne t.2.2 ht.2⟩

end Homotopy

end TopComb.Carriers
