import HananiTutteGenusThree.EmbeddingStarData
import HananiTutteGenusThree.EmbeddingSubdivision
import HananiTutteGenusThree.EmbeddingReduction
import TopComb.TransformationGroups.ExercisesIEquivariantApproximation

/-!
# Approximating an embedding by a minor of a fine triangulation

Milestone M6b (and M5, iteration) of the proof of `EmbeddingRotationPrinciple`.

* `isGenusTriangulation_iterated`: every iterated barycentric subdivision of a triangulation of
  the surface of genus `g` is again one.
* The realization of a graph (`graphComplex vertex edge`) is covered by the segments `γ d` of its
  darts. The closed half-stars `Hv v` of the vertices and the middle parts `Ce e` of the edges
  are compact and connected; `Hv v` meets `Ce e` when `v` is an end of `e`, and all other pairs
  are disjoint (`disjoint_Hv_Hv`, `disjoint_Ce_Ce`, `disjoint_Hv_Ce`).
* `reach_of_isPreconnected` (*nerve lemma*): the vertices of a complex whose open stars meet a
  preconnected set are joined inside this set of vertices by edges.
* `embeddingRotationPrinciple`: **the embedding–rotation principle.** An embedding of the graph in
  the surface of genus `g` carries the pieces into a triangulation `K₀` of the surface; a
  subdivision fine enough that no open star meets two disjoint pieces
  (`exists_iteratedSubdivision_star_subset`) gives star data, and star data give a rotation
  system (`hasRotationOfGenusLEWith_of_starData`).
-/

namespace HananiTutteGenusThree.Embedding

open TopComb TopComb.TriangulatedSurfaces TopComb.Pseudomanifold PreAbstractSimplicialComplex
open AbstractSimplicialComplex Set

set_option linter.unusedSectionVars false

/-! ### Iterated subdivisions -/

/-- **Iterated barycentric subdivisions of a triangulation of the surface of genus `g` are
triangulations of it**, for any decidable equality on the vertices. -/
theorem isGenusTriangulation_iterated (g : ℕ) : ∀ (r : ℕ) {V : Type} [DecidableEq V]
    (K : AbstractSimplicialComplex V), IsGenusTriangulation g K →
    ∀ (inst : DecidableEq (IteratedVertex r V K)),
      @IsGenusTriangulation g _ inst (iteratedSubdivision r K)
  | 0, V, instV, K, h, inst => by
    have : inst = instV := Subsingleton.elim _ _
    subst this
    exact h
  | r + 1, _, _, _, h, inst => isGenusTriangulation_iterated g r _ h.sd inst

theorem finite_iteratedVertex : ∀ (r : ℕ) {V : Type} [Finite V] (K : AbstractSimplicialComplex V),
    Finite (IteratedVertex r V K)
  | 0, _, _, _ => ‹_›
  | r + 1, _, _, K => finite_iteratedVertex r
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex)

/-! ### The segments of the darts in the realization of a graph -/

section GraphPieces

variable {D V E : Type} [DecidableEq V] [DecidableEq E] (vertex : D → V) (edge : D → E)

/-- The realization of the graph. -/
abbrev XG : Type := Nerve.Poly (Grid.graphComplex vertex edge)

/-- The closed simplex of a dart, in the full simplex on `V ⊕ E`. -/
def segFace (d : D) : TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex (V ⊕ E)) :=
  ⟨{Sum.inl (vertex d), Sum.inr (edge d)}, by
    show ({Sum.inl (vertex d), Sum.inr (edge d)} : Finset (V ⊕ E)).Nonempty
    simp⟩

/-- A vertex of the closed simplex of a dart. -/
noncomputable def segPt (d : D) (a : V ⊕ E) (ha : a ∈ (segFace vertex edge d).1) :
    StandardSimplex (segFace vertex edge d).1 :=
  ⟨Finsupp.single a 1, by
    let _ : DecidableEq (V ⊕ E) := Classical.decEq _
    rw [Finset.coe_image]; exact subset_convexHull ℝ _ ⟨a, ha, rfl⟩⟩

theorem mem_graphComplex_of_subset {s : Finset (V ⊕ E)} (d : D) (hs : s.Nonempty)
    (h : s ⊆ {Sum.inl (vertex d), Sum.inr (edge d)}) : s ∈ Grid.graphComplex vertex edge := by
  unfold Grid.graphComplex
  rw [Nerve.mem_generated]
  exact ⟨hs, _, ⟨d, rfl⟩, h⟩

/-- The point at parameter `s` (clamped to `[0, 1]`) of the segment of the dart `d`, from the
vertex `vertex d` to the edge point `edge d`. -/
noncomputable def gam (d : D) (s : ℝ) : XG vertex edge :=
  ⟨faceInclusion ⊤ (segFace vertex edge d)
      (StandardSimplex.lineMap (segPt vertex edge d (Sum.inl (vertex d)) (by simp [segFace]))
        (segPt vertex edge d (Sum.inr (edge d)) (by simp [segFace]))
        (projIcc 0 1 zero_le_one s)), by
    rw [TopComb.mem_poly]
    refine mem_graphComplex_of_subset vertex edge d ?_ ?_
    · exact (⊤ : AbstractSimplicialComplex (V ⊕ E)).isRelLowerSet_faces.prop_of_mem
        (support_mem _ _)
    · rw [faceInclusion_val]
      exact StandardSimplex.support_subset _⟩

theorem gam_val (d : D) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ((gam vertex edge d s).1 : V ⊕ E →₀ ℝ) =
      (1 - s) • Finsupp.single (Sum.inl (vertex d)) 1 +
        s • Finsupp.single (Sum.inr (edge d)) 1 := by
  simp only [gam, faceInclusion_val, StandardSimplex.coe_lineMap, projIcc_of_mem _ hs,
    AffineMap.lineMap_apply_module]
  rfl

theorem gam_coord (d : D) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (c : V ⊕ E) :
    ((gam vertex edge d s).1 : V ⊕ E →₀ ℝ) c =
      (1 - s) * (if c = Sum.inl (vertex d) then 1 else 0) +
        s * (if c = Sum.inr (edge d) then 1 else 0) := by
  rw [gam_val vertex edge d s hs]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  congr 2 <;> [exact if_congr eq_comm rfl rfl; exact if_congr eq_comm rfl rfl]

theorem continuous_gam (d : D) : Continuous (gam vertex edge d) := by
  unfold gam
  apply Continuous.subtype_mk
  refine (continuous_faceInclusion ⊤ (segFace vertex edge d)).comp ?_
  refine continuous_induced_rng.2 (continuous_pi fun c => ?_)
  have h : ∀ s : ℝ, ((StandardSimplex.lineMap
      (segPt vertex edge d (Sum.inl (vertex d)) (by simp [segFace]))
      (segPt vertex edge d (Sum.inr (edge d)) (by simp [segFace])) (projIcc 0 1 zero_le_one s) :
        StandardSimplex _) : V ⊕ E → ℝ) c =
      (1 - (projIcc 0 1 zero_le_one s : ℝ)) * (Finsupp.single (Sum.inl (vertex d)) (1 : ℝ) c) +
        (projIcc 0 1 zero_le_one s : ℝ) * (Finsupp.single (Sum.inr (edge d)) (1 : ℝ) c) := by
    intro s
    rw [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]
    rfl
  simp only [Function.comp_def, h]
  have hp : Continuous fun s : ℝ => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  fun_prop

end GraphPieces

section Pieces

variable {D V E : Type} [Finite D] [DecidableEq V] [DecidableEq E] (vertex : D → V)
  (edge : D → E)

/-- The closed half-star of a vertex `v`: the halves of the segments of the darts at `v`. -/
noncomputable def Hv (v : V) : Set (XG vertex edge) :=
  ⋃ d : {d // vertex d = v}, gam vertex edge d.1 '' Icc 0 (1 / 2)

/-- The middle part of an edge `e`: the halves of its two segments at the edge point. -/
noncomputable def Ce (e : E) : Set (XG vertex edge) :=
  ⋃ d : {d // edge d = e}, gam vertex edge d.1 '' Icc (1 / 2) 1

theorem isCompact_Hv (v : V) : IsCompact (Hv vertex edge v) :=
  isCompact_iUnion fun _ => isCompact_Icc.image (continuous_gam vertex edge _)

theorem isCompact_Ce (e : E) : IsCompact (Ce vertex edge e) :=
  isCompact_iUnion fun _ => isCompact_Icc.image (continuous_gam vertex edge _)

theorem gam_eq_of_val {d d' : D} {s s' : ℝ}
    (h : ((gam vertex edge d s).1 : V ⊕ E →₀ ℝ) = (gam vertex edge d' s').1) :
    gam vertex edge d s = gam vertex edge d' s' :=
  Subtype.ext (Subtype.ext h)

theorem isPreconnected_Hv (v : V) (hv : ∃ d, vertex d = v) :
    IsPreconnected (Hv vertex edge v) := by
  obtain ⟨d₀, hd₀⟩ := hv
  refine isPreconnected_iUnion ⟨gam vertex edge d₀ 0, mem_iInter.2 fun d => ⟨0, ?_, ?_⟩⟩
    fun _ => isPreconnected_Icc.image _ (continuous_gam vertex edge _).continuousOn
  · exact ⟨le_rfl, by norm_num⟩
  · apply gam_eq_of_val
    rw [gam_val vertex edge _ 0 ⟨le_rfl, zero_le_one⟩, gam_val vertex edge _ 0
      ⟨le_rfl, zero_le_one⟩, d.2, hd₀]
    simp

theorem isPreconnected_Ce (e : E) (he : ∃ d, edge d = e) :
    IsPreconnected (Ce vertex edge e) := by
  obtain ⟨d₀, hd₀⟩ := he
  refine isPreconnected_iUnion ⟨gam vertex edge d₀ 1, mem_iInter.2 fun d => ⟨1, ?_, ?_⟩⟩
    fun _ => isPreconnected_Icc.image _ (continuous_gam vertex edge _).continuousOn
  · exact ⟨by norm_num, le_rfl⟩
  · apply gam_eq_of_val
    rw [gam_val vertex edge _ 1 ⟨zero_le_one, le_rfl⟩, gam_val vertex edge _ 1
      ⟨zero_le_one, le_rfl⟩, d.2, hd₀]
    simp

theorem gam_coord_inl (d : D) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ((gam vertex edge d s).1 : V ⊕ E →₀ ℝ) (Sum.inl (vertex d)) = 1 - s := by
  rw [gam_coord vertex edge d s hs]; simp

theorem gam_coord_inr (d : D) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ((gam vertex edge d s).1 : V ⊕ E →₀ ℝ) (Sum.inr (edge d)) = s := by
  rw [gam_coord vertex edge d s hs]; simp

theorem gam_coord_other (d : D) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (c : V ⊕ E)
    (h1 : c ≠ Sum.inl (vertex d)) (h2 : c ≠ Sum.inr (edge d)) :
    ((gam vertex edge d s).1 : V ⊕ E →₀ ℝ) c = 0 := by
  rw [gam_coord vertex edge d s hs]; simp [h1, h2]

theorem disjoint_Hv_Hv {v w : V} (hvw : v ≠ w) :
    Disjoint (Hv vertex edge v) (Hv vertex edge w) := by
  rw [Set.disjoint_left]
  rintro x hx hx'
  obtain ⟨_, ⟨d, rfl⟩, s, hs, rfl⟩ := hx
  obtain ⟨_, ⟨d', rfl⟩, s', hs', h⟩ := hx'
  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
  have hs1' : s' ∈ Icc (0 : ℝ) 1 := ⟨hs'.1, by linarith [hs'.2]⟩
  have h1 := congrArg (fun x : XG vertex edge => (x.1 : V ⊕ E →₀ ℝ) (Sum.inl (vertex d.1))) h
  rw [gam_coord_inl vertex edge d.1 s hs1, gam_coord_other vertex edge d'.1 s' hs1' _
    (by rw [d.2, d'.2]; simpa using hvw) (by simp)] at h1
  linarith [hs.2]

theorem disjoint_Ce_Ce {e e' : E} (hee : e ≠ e') :
    Disjoint (Ce vertex edge e) (Ce vertex edge e') := by
  rw [Set.disjoint_left]
  rintro x hx hx'
  obtain ⟨_, ⟨d, rfl⟩, s, hs, rfl⟩ := hx
  obtain ⟨_, ⟨d', rfl⟩, s', hs', h⟩ := hx'
  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hs1' : s' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs'.1], hs'.2⟩
  have h1 := congrArg (fun x : XG vertex edge => (x.1 : V ⊕ E →₀ ℝ) (Sum.inr (edge d.1))) h
  rw [gam_coord_inr vertex edge d.1 s hs1, gam_coord_other vertex edge d'.1 s' hs1' _
    (by simp) (by rw [d.2, d'.2]; simpa using hee)] at h1
  linarith [hs.1]

theorem disjoint_Hv_Ce {v : V} {e : E} (hve : ∀ d, edge d = e → vertex d ≠ v) :
    Disjoint (Hv vertex edge v) (Ce vertex edge e) := by
  rw [Set.disjoint_left]
  rintro x hx hx'
  obtain ⟨_, ⟨d, rfl⟩, s, hs, rfl⟩ := hx
  obtain ⟨_, ⟨d', rfl⟩, s', hs', h⟩ := hx'
  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
  have hs1' : s' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs'.1], hs'.2⟩
  have h1 := congrArg (fun x : XG vertex edge => (x.1 : V ⊕ E →₀ ℝ) (Sum.inl (vertex d.1))) h
  rw [gam_coord_inl vertex edge d.1 s hs1, gam_coord_other vertex edge d'.1 s' hs1' _
    (by rw [d.2]; simpa using fun h' => hve d'.1 d'.2 h'.symm) (by simp)] at h1
  linarith [hs.2]

theorem junction_mem (d : D) :
    gam vertex edge d (1 / 2) ∈ Hv vertex edge (vertex d) ∩ Ce vertex edge (edge d) :=
  ⟨mem_iUnion.2 ⟨⟨d, rfl⟩, 1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩,
    mem_iUnion.2 ⟨⟨d, rfl⟩, 1 / 2, ⟨le_rfl, by norm_num⟩, rfl⟩⟩

end Pieces

/-! ### The nerve lemma for open stars -/

/-- **Nerve lemma.** The vertices whose open stars meet a preconnected set are joined, inside
this set of vertices, by edges of the complex. -/
theorem reach_of_isPreconnected {X : Type} [Fintype X] [DecidableEq X]
    (L : AbstractSimplicialComplex X) {S : Set L.Realization} (hS : IsPreconnected S)
    (W : Finset X) (hW : ∀ w, w ∈ W ↔ (L.openStarRealization w ∩ S).Nonempty) :
    ∀ x ∈ W, ∀ y ∈ W, Reach L.toPreAbstractSimplicialComplex (W : Set X) x y := by
  classical
  intro x hx
  let T : Set X := {w | w ∈ W ∧ Reach L.toPreAbstractSimplicialComplex (W : Set X) x w}
  have hadj : ∀ z w₁ w₂, z ∈ L.openStarRealization w₁ → z ∈ L.openStarRealization w₂ →
      w₁ = w₂ ∨ Adj L.toPreAbstractSimplicialComplex w₁ w₂ := by
    intro z w₁ w₂ h1 h2
    rw [mem_openStarRealization_iff_mem_support] at h1 h2
    by_cases h : w₁ = w₂
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      exact (L.toPreAbstractSimplicialComplex.isRelLowerSet_faces (support_mem L z)).2
        (by intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> assumption) (by simp)
  have hstep : ∀ w₁ w₂, w₁ ∈ T → w₂ ∈ W → (∃ z, z ∈ L.openStarRealization w₁ ∧
      z ∈ L.openStarRealization w₂) → w₂ ∈ T := by
    rintro w₁ w₂ ⟨hw₁, hr⟩ hw₂ ⟨z, h1, h2⟩
    rcases hadj z w₁ w₂ h1 h2 with rfl | h
    · exact ⟨hw₁, hr⟩
    · exact ⟨hw₂, hr.tail ⟨hw₁, hw₂, h⟩⟩
  let O₁ : Set L.Realization := ⋃ w ∈ T, L.openStarRealization w
  let O₂ : Set L.Realization := ⋃ w ∈ {w | w ∈ W ∧ w ∉ T}, L.openStarRealization w
  have ho₁ : IsOpen O₁ := isOpen_biUnion fun w _ => L.isOpen_openStarRealization w
  have ho₂ : IsOpen O₂ := isOpen_biUnion fun w _ => L.isOpen_openStarRealization w
  have hcov : S ⊆ O₁ ∪ O₂ := by
    intro z hz
    obtain ⟨w, hw⟩ := L.exists_mem_openStarRealization z
    have hwW : w ∈ W := (hW w).2 ⟨z, hw, hz⟩
    by_cases hwT : w ∈ T
    · exact Or.inl (mem_biUnion hwT hw)
    · exact Or.inr (mem_biUnion (show w ∈ {w | w ∈ W ∧ w ∉ T} from ⟨hwW, hwT⟩) hw)
  have hxT : x ∈ T := ⟨hx, Relation.ReflTransGen.refl⟩
  obtain ⟨z₀, hz₀, hz₀S⟩ := (hW x).1 hx
  have h₁ : (S ∩ O₁).Nonempty := ⟨z₀, hz₀S, mem_biUnion hxT hz₀⟩
  have h₂ : ¬(S ∩ O₂).Nonempty := by
    intro h
    obtain ⟨z, -, hz1, hz2⟩ := hS O₁ O₂ ho₁ ho₂ hcov h₁ h
    obtain ⟨w₁, hw₁, hz1⟩ := mem_iUnion₂.1 hz1
    obtain ⟨w₂, hw₂, hz2⟩ := mem_iUnion₂.1 hz2
    exact hw₂.2 (hstep w₁ w₂ hw₁ hw₂.1 ⟨z, hz1, hz2⟩)
  intro y hy
  obtain ⟨z, hz, hzS⟩ := (hW y).1 hy
  rcases hcov hzS with hz1 | hz2
  · obtain ⟨w₁, hw₁, hz1⟩ := mem_iUnion₂.1 hz1
    exact (hstep w₁ y hw₁ hy ⟨z, hz1, hz⟩).2
  · exact absurd ⟨z, hzS, hz2⟩ h₂

/-! ### The embedding–rotation principle -/

/-- **The embedding–rotation principle** (`EmbeddingRotationPrinciple`): a finite loopless
multigraph of minimum degree at least two that embeds in the closed orientable surface of genus
`g`, with a surjective colouring of its vertices by `c` colours that is constant along edges,
has a rotation system whose capped ribbon surface has Euler characteristic at least `2c - 2g`. -/
theorem embeddingRotationPrinciple : EmbeddingRotationPrinciple := by
  intro D V E _ _ _ _ _ _ rev vertex edge hrr hloop hfib hsurj hdeg c κ hκs hκe g hemb
  classical
  obtain ⟨f, hfc, hfi⟩ := hemb
  obtain ⟨V₀, _, _, K₀, hK₀⟩ := exists_isGenusTriangulation g
  obtain ⟨e₀⟩ := hK₀.2.2.2.2
  -- the embedding into the realization of the triangulation `K₀`
  let Ψ : XG vertex edge → K₀.Realization := fun x =>
    (Nerve.realizationHomeomorph K₀).symm (e₀.symm (f x))
  have hΨc : Continuous Ψ :=
    (Homeomorph.continuous _).comp ((Homeomorph.continuous _).comp hfc)
  have hΨi : Function.Injective Ψ := fun x y hxy =>
    hfi (e₀.symm.injective ((Nerve.realizationHomeomorph K₀).symm.injective hxy))
  have hvd : ∀ v, ∃ d, vertex d = v := fun v => by
    have h2 := hdeg v
    obtain ⟨⟨d, hd⟩⟩ : Nonempty {d // vertex d = v} := Fintype.card_pos_iff.1 (by omega)
    exact ⟨d, hd⟩
  -- the pieces
  let piece : V ⊕ E → Set K₀.Realization :=
    Sum.elim (fun v => Ψ '' Hv vertex edge v) (fun e => Ψ '' Ce vertex edge e)
  have hclosed : ∀ i, IsClosed (piece i) := by
    rintro (v | e)
    · exact ((isCompact_Hv vertex edge v).image hΨc).isClosed
    · exact ((isCompact_Ce vertex edge e).image hΨc).isClosed
  have hpre : ∀ i, IsPreconnected (piece i) := by
    rintro (v | e)
    · exact (isPreconnected_Hv vertex edge v (hvd v)).image _ hΨc.continuousOn
    · exact (isPreconnected_Ce vertex edge e (hsurj e)).image _ hΨc.continuousOn
  -- the open covering: `U p` avoids the pieces that do not contain `p`
  let U : K₀.Realization → Set K₀.Realization := fun p =>
    ⋂ i ∈ (Finset.univ.filter fun i => p ∉ piece i), (piece i)ᶜ
  have hUo : ∀ p, IsOpen (U p) := fun p =>
    isOpen_biInter_finset fun i _ => (hclosed i).isOpen_compl
  have hUc : ⋃ p, U p = univ := eq_univ_of_forall fun p =>
    mem_iUnion.2 ⟨p, mem_iInter₂.2 fun i hi => by simpa using hi⟩
  have hUm : ∀ p y i, y ∈ U p → y ∈ piece i → p ∈ piece i := fun p y i hy hyi => by
    by_contra h
    exact mem_iInter₂.1 hy i (by simp [h]) hyi
  -- a fine subdivision
  obtain ⟨r, hr⟩ := exists_iteratedSubdivision_star_subset K₀ U hUo hUc
  have : Finite (IteratedVertex r V₀ K₀) := finite_iteratedVertex r K₀
  let _ : Fintype (IteratedVertex r V₀ K₀) := Fintype.ofFinite _
  let _ : DecidableEq (IteratedVertex r V₀ K₀) := Classical.decEq _
  obtain ⟨hLs, hLc, hLo, hLχ, -⟩ := isGenusTriangulation_iterated g r K₀ hK₀ inferInstance
  let L := iteratedSubdivision r K₀
  let h := iteratedSubdivisionHomeomorph r K₀
  let A : V ⊕ E → Set L.Realization := fun i => h ⁻¹' piece i
  have hApre : ∀ i, IsPreconnected (A i) := fun i => by
    show IsPreconnected (h ⁻¹' piece i)
    rw [← h.image_symm]
    exact (hpre i).image _ h.symm.continuous.continuousOn
  -- the star data
  let Nset : V ⊕ E → Finset (IteratedVertex r V₀ K₀) := fun i =>
    Finset.univ.filter fun w => (L.openStarRealization w ∩ A i).Nonempty
  have hNset : ∀ i w, w ∈ Nset i ↔ (L.openStarRealization w ∩ A i).Nonempty := fun i w => by
    simp [Nset]
  have hNsetc : ∀ i, ∀ x ∈ Nset i, ∀ y ∈ Nset i,
      Reach L.toPreAbstractSimplicialComplex (Nset i : Set _) x y := fun i =>
    reach_of_isPreconnected L (hApre i) (Nset i) (hNset i)
  have hmeet : ∀ i j q, q ∈ piece i → q ∈ piece j → (Nset i ∩ Nset j).Nonempty := by
    intro i j q hi hj
    obtain ⟨w, hw⟩ := L.exists_mem_openStarRealization (h.symm q)
    have hq : h (h.symm q) = q := h.apply_symm_apply q
    refine ⟨w, Finset.mem_inter.2 ⟨(hNset i w).2 ⟨_, hw, ?_⟩, (hNset j w).2 ⟨_, hw, ?_⟩⟩⟩
    · show h (h.symm q) ∈ piece i; rw [hq]; exact hi
    · show h (h.symm q) ∈ piece j; rw [hq]; exact hj
  have hdisj : ∀ i j, Disjoint (piece i) (piece j) → Disjoint (Nset i) (Nset j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro w hwi hwj
    obtain ⟨y₁, hy₁, hy₁A⟩ := (hNset i w).1 hwi
    obtain ⟨y₂, hy₂, hy₂A⟩ := (hNset j w).1 hwj
    obtain ⟨p, hp⟩ := hr w
    exact Set.disjoint_left.1 hij (hUm p _ i (hp hy₁) hy₁A) (hUm p _ j (hp hy₂) hy₂A)
  have hpieceV : ∀ v w, v ≠ w → Disjoint (piece (Sum.inl v)) (piece (Sum.inl w)) :=
    fun v w hvw => (Set.disjoint_image_iff hΨi).2 (disjoint_Hv_Hv vertex edge hvw)
  have hpieceE : ∀ e e', e ≠ e' → Disjoint (piece (Sum.inr e)) (piece (Sum.inr e')) :=
    fun e e' hee => (Set.disjoint_image_iff hΨi).2 (disjoint_Ce_Ce vertex edge hee)
  have hpieceVE : ∀ v e, (∀ d, edge d = e → vertex d ≠ v) →
      Disjoint (piece (Sum.inl v)) (piece (Sum.inr e)) :=
    fun v e hve => (Set.disjoint_image_iff hΨi).2 (disjoint_Hv_Ce vertex edge hve)
  refine hasRotationOfGenusLEWith_of_starData hLs hLc hLo g hLχ rev vertex edge hrr hloop hfib
    hsurj hdeg (fun v => Nset (Sum.inl v)) (fun e => Nset (Sum.inr e))
    (fun v => hNsetc _) (fun v => ?_) (fun e => hNsetc _) (fun d => ?_)
    (fun v w hvw => hdisj _ _ (hpieceV v w hvw)) (fun e e' hee => hdisj _ _ (hpieceE e e' hee))
    (fun v e hve => hdisj _ _ (hpieceVE v e hve)) c κ hκs hκe
  · obtain ⟨d, hd⟩ := hvd v
    have hq : Ψ (gam vertex edge d (1 / 2)) ∈ piece (Sum.inl v) :=
      ⟨_, hd ▸ (junction_mem vertex edge d).1, rfl⟩
    obtain ⟨w, hw⟩ := hmeet _ _ _ hq hq
    exact ⟨w, (Finset.mem_inter.1 hw).1⟩
  · exact hmeet (Sum.inl (vertex d)) (Sum.inr (edge d)) _
      ⟨_, (junction_mem vertex edge d).1, rfl⟩ ⟨_, (junction_mem vertex edge d).2, rfl⟩

end HananiTutteGenusThree.Embedding
