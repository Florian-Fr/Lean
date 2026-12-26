module

public import TopComb.DavisComplex.CohomologicalDimension
public import TopComb.DavisComplex.TriangularFamilies

/-!
# The cohomology of a Coxeter group with coefficients in the group ring

Let `cs : CoxeterSystem M W` be a Coxeter system with finitely many simple reflections. Let `K` be
the order complex of the poset of the spherical sets, a model of the fundamental chamber of the
Davis complex, and for `w` in `W` let `K^w` be the full subcomplex on the spherical sets that are
not contained in the descent set of `w`. This is the union of the mirrors of the simple reflections
that are not descents of `w`.

* `TopComb.DavisComplex.nonempty_groupCohomologyIso`: **the theorem of M. W. Davis on the
  cohomology with coefficients in the group ring**, for a subgroup `Γ` of finite index such that the
  orders of its finite stabilizers are invertible in `k`: the group `H^n(Γ; k Γ)` is the direct sum
  over all `w` in `W` of the groups `H^n(K, K^w; k)`.
* `TopComb.DavisComplex.nonempty_groupCohomologyIso_of_torsionFree`: the case of torsion-free
  subgroups, for all rings of coefficients.
* `TopComb.DavisComplex.nonempty_groupCohomologyIso_of_isUnit`: the case of coefficients in which
  the orders of the finite standard parabolic subgroups are invertible.

The proof uses the folding maps: for every `w` the simplices of the Davis complex that have a vertex
contained in the coset of `w` by the parabolic subgroup of its descent set are mapped to `K` by
their types. The family of these maps is triangular with respect to the length.

## References

* M. W. Davis, *The cohomology of a Coxeter group with group ring coefficients*, 1998.
* M. W. Davis, *The geometry and topology of Coxeter groups*, Princeton University Press, 2008.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti AbstractSimplicialComplex TopComb.Smith
open Finsupp DirectSum TopComb.Nerve MulAction TopComb.Coxeter

universe u

namespace TopComb.DavisComplex

variable {B W : Type u} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

open SphericalCoset

/-! ### Longest elements -/

/-- If all elements of the spherical set `T` are descents of `w`, then `w` is the longest element of
its coset: `ℓ (w t) + ℓ t = ℓ w` for `t` in `W_T`. -/
theorem length_mul_add_of_subset_descentSet {T : Set B} (hT : IsSpherical cs T) {w t : W}
    (hw : T ⊆ descentSet cs w) (ht : t ∈ cs.parabolic T) :
    cs.length (w * t) + cs.length t = cs.length w := by
  obtain ⟨v, hv, hvT, hmax⟩ := hT.exists_longest
  obtain ⟨⟨u, x⟩, ⟨hu, hx, rfl⟩, -⟩ := cs.existsUnique_isMinimalCosetRep_mul T w
  obtain rfl : v = x := eq_of_subset_descentSet cs hv hx hvT fun i hi => by_contra fun h =>
    cs.not_isRightDescent_mul_of_isMinimalCosetRep hu hx (cs.simple_mem_parabolic hi) h (hw hi)
  have h := hmax t ht
  change cs.length (u * v * t) + cs.length t = cs.length (u * v)
  rw [mul_assoc, cs.length_mul_of_isMinimalCosetRep hu (mul_mem hv ht),
    cs.length_mul_of_isMinimalCosetRep hu hv]
  omega

/-- Every spherical coset has an element such that all elements of the type are descents. -/
theorem exists_mem_type_subset_descentSet (C : SphericalCoset cs) :
    ∃ w ∈ C, C.type ⊆ descentSet cs w := by
  obtain ⟨x, T, hT, rfl⟩ := C.exists_eq_mk
  obtain ⟨v, hv, hvT, -⟩ := hT.exists_longest
  obtain ⟨⟨u, y⟩, ⟨hu, hy, rfl⟩, -⟩ := cs.existsUnique_isMinimalCosetRep_mul T x
  refine ⟨u * v, ?_, fun i hi => ?_⟩
  · rw [mem_mk]
    simpa [mul_assoc] using mul_mem (inv_mem hy) hv
  · rw [type_mk] at hi
    have h := hvT hi
    rw [mem_descentSet, CoxeterSystem.IsRightDescent] at h ⊢
    rw [mul_assoc, cs.length_mul_of_isMinimalCosetRep hu hv,
      cs.length_mul_of_isMinimalCosetRep hu (mul_mem hv (cs.simple_mem_parabolic hi))]
    omega

variable (cs) in
/-- The coset of `w` by the parabolic subgroup of its descent set. -/
def descentCoset (w : W) : SphericalCoset cs :=
  mk w (descentSet cs w) (isSpherical_descentSet cs w)

theorem self_mem_descentCoset (w : W) : w ∈ descentCoset cs w := self_mem_mk ..

theorem type_descentCoset (w : W) : (descentCoset cs w).type = descentSet cs w := type_mk ..

/-- The element `w` is the only longest element of the coset by the parabolic subgroup of its
descent set. -/
theorem length_lt_of_mem_descentCoset {w x : W} (hx : x ∈ descentCoset cs w) (hne : x ≠ w) :
    cs.length x < cs.length w := by
  have h := length_mul_add_of_subset_descentSet (isSpherical_descentSet cs w) subset_rfl
    (mem_mk.mp hx)
  rw [mul_inv_cancel_left] at h
  have h₁ : cs.length (w⁻¹ * x) ≠ 0 := fun h₀ =>
    hne (inv_mul_eq_one.mp (cs.length_eq_zero_iff.mp h₀)).symm
  omega

/-! ### The chamber and its subcomplexes -/

variable (cs) in
/-- The model of the chamber: the order complex of the poset of the spherical sets. -/
def sphericalComplex : AbstractSimplicialComplex {T : Set B // IsSpherical cs T} :=
  orderComplex {T : Set B // IsSpherical cs T}

variable (cs) in
/-- The subcomplex of the chamber that belongs to `w`: the full subcomplex on the spherical sets
that are not contained in the descent set of `w`. It is the union of the mirrors of the simple
reflections that are not descents of `w`. -/
def outComplex (w : W) : PreAbstractSimplicialComplex {T : Set B // IsSpherical cs T} :=
  fullSub (sphericalComplex cs).toPreAbstractSimplicialComplex {T | ¬ T.1 ⊆ descentSet cs w}

/-- The type of a coset as an element of the poset of the spherical sets. -/
def sphericalType (C : SphericalCoset cs) : {T : Set B // IsSpherical cs T} :=
  ⟨C.type, C.isSpherical_type⟩

theorem image_sphericalType_mem {σ : Finset (SphericalCoset cs)} (hσ : σ ∈ davisComplex cs)
    [DecidableEq {T : Set B // IsSpherical cs T}] :
    σ.image sphericalType ∈ sphericalComplex cs := by
  obtain ⟨h₁, h₂⟩ := mem_orderComplex_iff'.1 hσ
  refine mem_orderComplex_iff'.2 ⟨h₁.image _, ?_⟩
  simp only [Finset.forall_mem_image]
  exact fun C hC D hD => (h₂ C hC D hD).imp type_mono type_mono

/-- The map of the types is injective on the simplices. -/
theorem injOn_sphericalType {σ : Finset (SphericalCoset cs)} (hσ : σ ∈ davisComplex cs) :
    Set.InjOn sphericalType (σ : Set (SphericalCoset cs)) := fun C hC D hD h => by
  have h' : C.type = D.type := congrArg Subtype.val h
  exact ((mem_orderComplex_iff'.1 hσ).2 C hC D hD).elim (fun h₁ => eq_of_le_of_type_eq h₁ h')
    fun h₁ => (eq_of_le_of_type_eq h₁ h'.symm).symm

/-- If a simplex has a vertex contained in the coset `w W_D`, where `D` is the descent set of `w`,
then the types of the vertices that are not contained in this coset are not contained in `D`. -/
theorem not_type_subset_of_mem {σ : Finset (SphericalCoset cs)} (hσ : σ ∈ davisComplex cs) {w : W}
    {C E : SphericalCoset cs} (hC : C ∈ σ) (hE : E ∈ σ) (hCw : C ≤ descentCoset cs w)
    (hEw : ¬ E ≤ descentCoset cs w) : ¬ E.type ⊆ descentSet cs w := fun h => by
  rcases (mem_orderComplex_iff'.1 hσ).2 C hC E hE with h₁ | h₁
  · obtain ⟨x, hx⟩ := C.nonempty
    exact hEw ((le_iff_type_subset (h₁ hx) (hCw hx)).mpr (by rwa [type_descentCoset]))
  · exact hEw (h₁.trans hCw)

/-- Every simplex of the Davis complex is contained in the chamber of the longest element of its
smallest vertex. -/
theorem exists_mem_type_subset {σ : Finset (SphericalCoset cs)} (hσ : σ ∈ davisComplex cs) :
    ∃ w, (∀ C ∈ σ, w ∈ C) ∧ ∃ C ∈ σ, C.type ⊆ descentSet cs w ∧ ∀ D ∈ σ, C ≤ D := by
  obtain ⟨h₁, h₂⟩ := mem_orderComplex_iff'.1 hσ
  obtain ⟨C, hC, hmin⟩ := σ.exists_minimal h₁
  have h (D) (hD : D ∈ σ) : C ≤ D := (h₂ C hC D hD).elim id fun h => hmin hD h
  obtain ⟨w, hw, hw'⟩ := exists_mem_type_subset_descentSet C
  exact ⟨w, fun D hD => h D hD hw, C, hC, hw', h⟩

/-- The lift of a simplex of the model of the chamber to the chamber of `w`. -/
def liftCell (w : W) {L : PreAbstractSimplicialComplex {T : Set B // IsSpherical cs T}} {n : ℕ}
    (c : RelCell (sphericalComplex cs) L n) : RelCell (davisComplex cs) ⊥ n where
  cell := ⟨⟨c.cell.1.1.map ⟨fun T => mk w T.1 T.2, fun S T h =>
      Subtype.ext (by simpa using congrArg SphericalCoset.type h)⟩, by
    obtain ⟨h₁, h₂⟩ := mem_orderComplex_iff'.1 c.cell.1.2
    refine mem_orderComplex_iff'.2 ⟨h₁.map, ?_⟩
    simp only [Finset.forall_mem_map]
    exact fun S hS T hT => (h₂ S hS T hT).imp (fun h => (chamberIso cs w).monotone h)
      fun h => (chamberIso cs w).monotone h⟩, by rw [Finset.card_map]; exact c.cell.2⟩
  notMem h := h.elim

theorem mem_liftCell {w : W} {L : PreAbstractSimplicialComplex {T : Set B // IsSpherical cs T}}
    {n : ℕ} {c : RelCell (sphericalComplex cs) L n} {C : SphericalCoset cs} :
    C ∈ (liftCell w c).cell.1.1 ↔ ∃ T ∈ c.cell.1.1, mk w T.1 T.2 = C := Finset.mem_map

theorem eq_liftCell [DecidableEq {T : Set B // IsSpherical cs T}] {w : W}
    {L : PreAbstractSimplicialComplex {T : Set B // IsSpherical cs T}} {n : ℕ}
    {c : RelCell (davisComplex cs) ⊥ n} (hw : ∀ C ∈ c.cell.1.1, w ∈ C)
    {d : RelCell (sphericalComplex cs) L n} (h : c.cell.1.1.image sphericalType = d.cell.1.1) :
    c = liftCell w d := by
  refine RelCell.ext (RealizationCell.ext (Finset.ext fun C => ?_))
  rw [mem_liftCell, ← h]
  constructor
  · exact fun hC => ⟨sphericalType C, Finset.mem_image_of_mem _ hC, (eq_mk_of_mem (hw C hC)).symm⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hT
    exact (eq_mk_of_mem (hw D hD)) ▸ hD

theorem image_liftCell [DecidableEq {T : Set B // IsSpherical cs T}] (w : W)
    {L : PreAbstractSimplicialComplex {T : Set B // IsSpherical cs T}} {n : ℕ}
    (d : RelCell (sphericalComplex cs) L n) :
    (liftCell w d).cell.1.1.image sphericalType = d.cell.1.1 := by
  ext T
  rw [Finset.mem_image]
  constructor
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨T, hT, rfl⟩ := mem_liftCell.mp hC
    have h : sphericalType (mk w T.1 T.2) = T := Subtype.ext (type_mk ..)
    rwa [h]
  · exact fun hT => ⟨_, mem_liftCell.mpr ⟨T, hT, rfl⟩, Subtype.ext (type_mk ..)⟩

/-- The simplices with a vertex in a finite set of cosets are finite in number. -/
theorem finite_cells_of_exists_mem [Finite B] {F : Set (SphericalCoset cs)} (hF : F.Finite)
    (n : ℕ) : {c : RelCell (davisComplex cs) ⊥ n | ∃ C ∈ c.cell.1.1, C ∈ F}.Finite := by
  refine Set.Finite.of_finite_image (f := fun c => c.cell.1.1) ((hF.biUnion fun C _ =>
    finite_faces_of_mem cs C).subset ?_) fun c _ d _ h => RelCell.ext (RealizationCell.ext h)
  rintro _ ⟨c, ⟨C, hC, hCF⟩, rfl⟩
  exact Set.mem_biUnion hCF ⟨c.cell.1.2, hC⟩

/-- Every simplex of the Davis complex is the lift of its type to the chamber of the longest element
of its smallest vertex. -/
theorem exists_eq_liftCell [DecidableEq {T : Set B // IsSpherical cs T}] {n : ℕ}
    (c : RelCell (davisComplex cs) ⊥ n) :
    ∃ w, ∃ d : RelCell (sphericalComplex cs) (outComplex cs w) n,
      c = liftCell w d ∧ c.cell.1.1.image sphericalType = d.cell.1.1 ∧
        ∀ C ∈ c.cell.1.1, ∀ D, C ≤ D → w ∈ D := by
  obtain ⟨w, hw, C, hC, hCw, hmin⟩ := exists_mem_type_subset c.cell.1.2
  let d : RelCell (sphericalComplex cs) (outComplex cs w) n :=
    ⟨⟨⟨_, image_sphericalType_mem c.cell.1.2⟩, by
      rw [Finset.card_image_of_injOn (injOn_sphericalType c.cell.1.2), c.cell.2]⟩, fun h =>
        h.2 (Finset.mem_image_of_mem _ hC) hCw⟩
  exact ⟨w, d, eq_liftCell hw rfl, rfl, fun E hE D hED => hED (hw E hE)⟩

variable (cs) in
/-- The set of the spherical cosets that are not contained in the coset of `w` by the parabolic
subgroup of its descent set. -/
def farSet (w : W) : Set (SphericalCoset cs) := {C | ¬ C ≤ descentCoset cs w}

theorem not_subset_farSet_iff {w : W} {σ : Finset (SphericalCoset cs)} :
    ¬ (σ : Set (SphericalCoset cs)) ⊆ farSet cs w ↔ ∃ C ∈ σ, C ≤ descentCoset cs w := by
  rw [Set.not_subset]
  exact exists_congr fun C => and_congr_right fun _ => not_not

theorem sphericalType_mem_of_mem_farSet {w : W} {σ : Finset (SphericalCoset cs)}
    (hσ : σ ∈ davisComplex cs) (h : ¬ (σ : Set (SphericalCoset cs)) ⊆ farSet cs w)
    {C : SphericalCoset cs} (hC : C ∈ σ) (hCw : C ∈ farSet cs w) :
    sphericalType C ∈ {T : {T : Set B // IsSpherical cs T} | ¬ T.1 ⊆ descentSet cs w} := by
  obtain ⟨D, hD, hD'⟩ := not_subset_farSet_iff.mp h
  exact not_type_subset_of_mem hσ hD hC hD' hCw

theorem notMem_outComplex [DecidableEq {T : Set B // IsSpherical cs T}] {w : W}
    {σ : Finset (SphericalCoset cs)} (h : ¬ (σ : Set (SphericalCoset cs)) ⊆ farSet cs w) :
    σ.image sphericalType ∉ outComplex cs w := fun h' => by
  obtain ⟨C, hC, hCw⟩ := not_subset_farSet_iff.mp h
  have h₃ := type_mono hCw
  rw [type_descentCoset] at h₃
  have h₄ := (mem_fullSub.mp h').2
  exact h₄ (Finset.mem_coe.mpr (Finset.mem_image_of_mem sphericalType hC)) h₃

theorem finite_cells_not_subset_farSet [Finite B] (w : W) (n : ℕ) :
    {c : RelCell (davisComplex cs) ⊥ n |
      ¬ (c.cell.1.1 : Set (SphericalCoset cs)) ⊆ farSet cs w}.Finite :=
  (finite_cells_of_exists_mem (finite_Iic (descentCoset cs w)) n).subset fun _ hc =>
    not_subset_farSet_iff.mp hc

theorem liftCell_not_subset_farSet {w : W} {n : ℕ}
    (d : RelCell (sphericalComplex cs) (outComplex cs w) n) :
    ¬ ((liftCell w d).cell.1.1 : Set (SphericalCoset cs)) ⊆ farSet cs w := by
  have h : ¬ ∀ T ∈ d.cell.1.1, ¬ T.1 ⊆ descentSet cs w := fun h =>
    d.notMem (mem_fullSub.mpr ⟨d.cell.1.2, h⟩)
  push Not at h
  obtain ⟨T, hT, hTw⟩ := h
  exact not_subset_farSet_iff.mpr ⟨_, mem_liftCell.mpr ⟨T, hT, rfl⟩,
    mk_le_mk_iff.mpr ⟨hTw, by simp⟩⟩

theorem liftCell_subset_farSet {w v : W} {n : ℕ}
    (d : RelCell (sphericalComplex cs) (outComplex cs w) n) (hvw : v ≠ w)
    (h : cs.length v ≤ cs.length w) :
    ((liftCell w d).cell.1.1 : Set (SphericalCoset cs)) ⊆ farSet cs v := by
  by_contra h'
  obtain ⟨C, hC, hCv⟩ := not_subset_farSet_iff.mp h'
  obtain ⟨T, hT, rfl⟩ := mem_liftCell.mp hC
  exact absurd (length_lt_of_mem_descentCoset (hCv (self_mem_mk ..)) hvw.symm) (by omega)

theorem eq_liftCell_or_exists [DecidableEq {T : Set B // IsSpherical cs T}] {w : W} {n : ℕ}
    {c : RelCell (davisComplex cs) ⊥ n}
    (hc : ¬ (c.cell.1.1 : Set (SphericalCoset cs)) ⊆ farSet cs w)
    {d : RelCell (sphericalComplex cs) (outComplex cs w) n}
    (hd : c.cell.1.1.image sphericalType = d.cell.1.1) :
    c = liftCell w d ∨ ∃ v, ∃ d' : RelCell (sphericalComplex cs) (outComplex cs v) n,
      cs.length v < cs.length w ∧ c = liftCell v d' := by
  obtain ⟨C, hC, hCw⟩ := not_subset_farSet_iff.mp hc
  obtain ⟨v, d', h, h', hv⟩ := exists_eq_liftCell c
  rcases eq_or_ne v w with rfl | hvw
  · exact .inl (eq_liftCell (fun E hE => hv E hE E le_rfl) hd)
  · exact .inr ⟨v, d', length_lt_of_mem_descentCoset (hv C hC _ hCw) hvw, h⟩

/-- A subgroup of finite index has finitely many orbits on the simplices of the Davis complex. -/
theorem finite_orbits_cells [Finite B] (Γ : Subgroup W) [Γ.FiniteIndex] (n : ℕ) :
    Finite (orbitRel.Quotient Γ (RelCell (davisComplex cs) ⊥ n)) := by
  have : Finite (Quotient (QuotientGroup.rightRel Γ)) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel Γ).symm
  have hA := finite_cells_of_exists_mem (Set.finite_iUnion
    fun q : Quotient (QuotientGroup.rightRel Γ) => finite_chamber cs q.out) n
  have := hA.to_subtype
  refine Finite.of_surjective (fun c : {c : RelCell (davisComplex cs) ⊥ n |
    ∃ C ∈ c.cell.1.1, C ∈ ⋃ q : Quotient (QuotientGroup.rightRel Γ), chamber cs q.out} =>
      (Quotient.mk _ c.1 : orbitRel.Quotient Γ (RelCell (davisComplex cs) ⊥ n))) fun a => ?_
  obtain ⟨c, rfl⟩ := Quotient.exists_rep a
  obtain ⟨C, hC⟩ := (mem_orderComplex_iff'.1 c.cell.1.2).1
  obtain ⟨w, hw⟩ := C.nonempty
  have h : QuotientGroup.rightRel Γ (Quotient.mk (QuotientGroup.rightRel Γ) w).out w :=
    Quotient.exact (Quotient.out_eq _)
  rw [QuotientGroup.rightRel_apply] at h
  let g : Γ := ⟨_, inv_mem h⟩
  refine ⟨⟨g • c, g • C, ?_, Set.mem_iUnion.mpr ⟨Quotient.mk _ w, ?_⟩⟩, Quotient.sound ⟨g, rfl⟩⟩
  · rw [RelCell.smul_cell_val]
    exact Finset.mem_map_of_mem _ hC
  · have h' := (smul_mem_chamber_iff cs (x := g.1)).mpr (show C ∈ chamber cs w from hw)
    have h'' : g.1 * w = (Quotient.mk (QuotientGroup.rightRel Γ) w).out := by simp [g]
    rwa [h''] at h'

/-! ### Linear orders -/

/-- For an invariant map `t` to a linearly ordered set there are linear orders on the points and on
the orbits such that the projection to the orbits and the map `t` are monotone. -/
theorem exists_linearOrder_monotone {G V S : Type*} [Group G] [MulAction G V] [LinearOrder S]
    (t : V → S) (ht : ∀ (g : G) (v : V), t (g • v) = t v) :
    ∃ (_ : LinearOrder V) (_ : LinearOrder (orbitRel.Quotient G V)), IsOrbitOrder G V ∧
      Monotone t := by
  let q : orbitRel.Quotient G V → S := Quotient.lift t fun _ _ ⟨g, h⟩ => h ▸ ht g _
  let o₁ : LinearOrder (orbitRel.Quotient G V) :=
    letI : LinearOrder (orbitRel.Quotient G V) := IsWellOrder.linearOrder WellOrderingRel
    LinearOrder.lift' (fun a => toLex (q a, a)) fun a b h => by
      simpa using congrArg (fun p => (ofLex p).2) h
  let o₂ : LinearOrder V :=
    letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
    LinearOrder.lift' (fun v => toLex (orbitQuotMk G v, v)) fun a b h => by
      simpa using congrArg (fun p => (ofLex p).2) h
  have h₁ : Monotone (orbitQuotMk G : V → orbitRel.Quotient G V) := fun v w hvw => by
    let _ : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
    have h : toLex (orbitQuotMk G v, v) ≤ toLex (orbitQuotMk G w, w) := hvw
    exact Prod.Lex.monotone_fst _ _ h
  have h₂ : Monotone q := fun a b hab => by
    let _ : LinearOrder (orbitRel.Quotient G V) := IsWellOrder.linearOrder WellOrderingRel
    have h : toLex (q a, a) ≤ toLex (q b, b) := hab
    exact Prod.Lex.monotone_fst _ _ h
  exact ⟨o₂, o₁, ⟨h₁⟩, h₂.comp h₁⟩

/-! ### The theorem -/

variable (cs) in
/-- The map of the types as a simplicial map. -/
def typeMap [DecidableEq {T : Set B // IsSpherical cs T}] :
    PreAbstractSimplicialComplex.SimplicialMap (davisComplex cs).toPreAbstractSimplicialComplex
      (sphericalComplex cs).toPreAbstractSimplicialComplex where
  toFun := sphericalType
  map_face' := fun _ hσ => image_sphericalType_mem hσ

theorem image_typeMap [DecidableEq {T : Set B // IsSpherical cs T}]
    (σ : Finset (SphericalCoset cs)) : σ.image (typeMap cs) = σ.image sphericalType := rfl

theorem strictMonoOn_of_injOn {V S : Type*} [LinearOrder V] [LinearOrder S] {t : V → S}
    (h : Monotone t) {s : Set V} (hs : Set.InjOn t s) : StrictMonoOn t s := fun _ ha _ hb hab =>
  (h hab.le).lt_of_ne fun h' => hab.ne (hs ha hb h')

/-- **The cohomology of a Coxeter group with coefficients in the group ring** (M. W. Davis, *The
cohomology of a Coxeter group with group ring coefficients*, 1998). Let `Γ` be a subgroup of finite
index of a Coxeter group `W` with finitely many simple reflections, and let the orders of the
stabilizers of the spherical cosets in `Γ` be finite and invertible in `k`. Then `H^n(Γ; k Γ)` is
the direct sum over all `w` in `W` of the cohomology `H^n(K, K^w; k)` of the chamber `K` relative to
the union `K^w` of the mirrors of the simple reflections that are not descents of `w`. The linear
order of the spherical sets is only used for the orientation of the simplices. -/
theorem nonempty_groupCohomologyIso [Finite B] [LinearOrder {T : Set B // IsSpherical cs T}]
    (Γ : Subgroup W) [Γ.FiniteIndex] (k : Type u) [CommRing k]
    (hst : ∀ C : SphericalCoset cs, Finite (stabilizer Γ C) ∧
      IsUnit (Nat.card (stabilizer Γ C) : k)) (n : ℕ) :
    Nonempty (groupCohomology (Rep.leftRegular k Γ) n ≅ ModuleCat.of k (⨁ w : W,
      relCohomology (sphericalComplex cs) (outComplex cs w) k (ModuleCat.of k k) n)) := by
  classical
  let _ : DecidableEq {T : Set B // IsSpherical cs T} := fun S T => LinearOrder.toDecidableEq S T
  let f := @typeMap _ _ _ _ cs fun S T : {T : Set B // IsSpherical cs T} =>
    LinearOrder.toDecidableEq S T
  have hcontr := contractibleSpace_davisComplex cs
  have horb := finite_orbits_cells (cs := cs) Γ
  obtain ⟨o₁, o₂, h₁, h₂⟩ := exists_linearOrder_monotone (G := Γ)
    (sphericalType : SphericalCoset cs → _) fun g C => Subtype.ext (type_smul g.1 C)
  have hf := fun (σ) (hσ : σ ∈ davisComplex cs) =>
    strictMonoOn_of_injOn (t := f) h₂ (injOn_sphericalType hσ)
  have hA := fun (w : W) (σ) (hσ : σ ∈ davisComplex cs)
    (h : ¬ (σ : Set (SphericalCoset cs)) ⊆ farSet cs w) (C) (hC : C ∈ σ)
    (hCA : C ∈ farSet cs w) => sphericalType_mem_of_mem_farSet hσ h hC hCA
  have hgood (w : W) (m : ℕ) (c : RelCell (davisComplex cs) ⊥ m)
      (h : ¬ (c.cell.1.1 : Set (SphericalCoset cs)) ⊆ farSet cs w) :
      (cellMap (f := f) hf c.cell).1.1 ∉ outComplex cs w := by
    rw [cellMap_val]
    exact notMem_outComplex h
  let p (m : ℕ) (w : W) (c : RelCell (davisComplex cs) ⊥ m) :
      Option (RelCell (sphericalComplex cs) (outComplex cs w) m) :=
    if h : (c.cell.1.1 : Set (SphericalCoset cs)) ⊆ farSet cs w then none
    else some (RelCell.mk (cellMap (f := f) hf c.cell) (hgood w m c h))
  have hsome {m : ℕ} {w : W} {c : RelCell (davisComplex cs) ⊥ m}
      {d : RelCell (sphericalComplex cs) (outComplex cs w) m} (h : p m w c = some d) :
      ¬ (c.cell.1.1 : Set (SphericalCoset cs)) ⊆ farSet cs w ∧
        d.cell = cellMap (f := f) hf c.cell := by
    by_cases hc : (c.cell.1.1 : Set (SphericalCoset cs)) ⊆ farSet cs w
    · simp [p, hc] at h
    · simp only [p, dite_eq_right hc, Option.some.injEq] at h
      exact ⟨hc, h ▸ rfl⟩
  refine nonempty_groupCohomologyIso_directSum (isAcyclic_of_contractibleSpace _ k) hst
    (fun w => relChainComplex (sphericalComplex cs) (outComplex cs w) k)
    (fun w => localChainMap (f := f) hf k (hA w)) (fun w m => ?_) (fun m => ?_) n
  · refine (finite_cells_not_subset_farSet w m).subset fun c hc h => hc ?_
    exact localMap_single_of_subset f hf _ _ k h 1
  · refine bijective_toModule_of_triangular
      (fun w => localMap f hf (farSet cs w) _ k m) _ (p m) ?_ ?_ (fun w => liftCell w)
      ?_ cs.length ?_ ?_ ?_ _
    · intro w c d h
      obtain ⟨hc, hd⟩ := hsome h
      rw [localMap_single_of_not_subset _ _ _ _ _ hc]
      exact (RelChain.proj_single_of_notMem (L := outComplex cs w) (hgood w m c hc) 1).trans
        (congrArg (fun x => single x (1 : k)) (RelCell.ext hd.symm))
    · intro w c h
      refine localMap_single_of_subset _ _ _ _ _ ?_ _
      by_contra hc
      simp [p, hc] at h
    · intro w d
      have hc := liftCell_not_subset_farSet d
      refine (dite_eq_right hc).trans (congrArg Option.some (RelCell.ext (RealizationCell.ext ?_)))
      exact (cellMap_val f hf _).trans (image_liftCell w d)
    · intro w d v hvw hv
      exact dite_eq_left (liftCell_subset_farSet d hvw hv)
    · intro c
      obtain ⟨w, d, h, -⟩ := exists_eq_liftCell c
      exact ⟨w, d, h⟩
    · intro w c d h
      obtain ⟨hc, hd⟩ := hsome h
      refine eq_liftCell_or_exists hc ?_
      rw [hd, cellMap_val]
      rfl

/-- **The cohomology of a torsion-free subgroup of finite index of a Coxeter group** with
coefficients in the group ring, for all rings `k`: it is the direct sum over all `w` in `W` of the
groups `H^n(K, K^w; k)`. -/
theorem nonempty_groupCohomologyIso_of_torsionFree [Finite B]
    [LinearOrder {T : Set B // IsSpherical cs T}] {Γ : Subgroup W} [Γ.FiniteIndex]
    (hΓ : ∀ x ∈ Γ, IsOfFinOrder x → x = 1) (k : Type u) [CommRing k] (n : ℕ) :
    Nonempty (groupCohomology (Rep.leftRegular k Γ) n ≅ ModuleCat.of k (⨁ w : W,
      relCohomology (sphericalComplex cs) (outComplex cs w) k (ModuleCat.of k k) n)) := by
  refine nonempty_groupCohomologyIso Γ k (fun C => ?_) n
  have : Subsingleton (stabilizer Γ C) := ⟨fun x y => by
    have h (x : stabilizer Γ C) : x = 1 :=
      Subtype.ext (Subtype.ext (eq_one_of_smul_eq (hΓ _ x.1.2) (C := C) x.2))
    rw [h x, h y]⟩
  exact ⟨inferInstance, by rw [Nat.card_unique, Nat.cast_one]; exact isUnit_one⟩

/-- **The cohomology of a subgroup of finite index of a Coxeter group** with coefficients in the
group ring over a ring `k` in which the orders of the finite standard parabolic subgroups are
invertible, for example a field of characteristic zero. -/
theorem nonempty_groupCohomologyIso_of_isUnit [Finite B]
    [LinearOrder {T : Set B // IsSpherical cs T}] (Γ : Subgroup W) [Γ.FiniteIndex] (k : Type u)
    [CommRing k] (hk : ∀ T, IsSpherical cs T → IsUnit (Nat.card (cs.parabolic T) : k)) (n : ℕ) :
    Nonempty (groupCohomology (Rep.leftRegular k Γ) n ≅ ModuleCat.of k (⨁ w : W,
      relCohomology (sphericalComplex cs) (outComplex cs w) k (ModuleCat.of k k) n)) :=
  nonempty_groupCohomologyIso Γ k (isUnit_natCard_stabilizer hk Γ) n

end TopComb.DavisComplex
