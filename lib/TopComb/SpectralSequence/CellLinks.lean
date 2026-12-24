module

public import TopComb.SpectralSequence.ReducedCells
public import TopComb.Trisp.StarIso

/-!
# Relative cochains and links of vertices

Let `X` be a trisp and `Y` a subcomplex, such that a simplex belongs to `Y` if all its vertices do,
and such that no edge of `X` has both ends outside `Y`. Then every simplex outside `Y` has exactly
one vertex `v` outside `Y`, and is given by a simplex of the link of `v`, or by the empty simplex.
Hence the relative cochains of `(X, Y)` of degree `n` are the product over these vertices of the
cochains of degree `n - 1` of the links, where the constants are the cochains of degree `-1`.

* `TopComb.linkCochainMap`: the chain map from `C*(X, Y)` to the augmented cochains of the link of
  `v`. The value on a simplex `τ` of the link is `(-1)^{i+n}` times the value on the `n`-simplex
  with the vertex `v` at the place `i` and with the opposite face `τ`.
* `TopComb.bijective_linkCochainMap`: together these maps are bijective.
* `TopComb.relativeCohomologyLinkEquiv`: `Hⁿ(X, Y) ≅ ∏ H̃^{n-1}(lk v)`.
* `TopComb.subsingleton_augCellCohomology_of_isStarOf`: the reduced cohomology of a trisp that
  is the star of a vertex vanishes, with all coefficients.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 16.4.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module Opposite Simplicial SSet

universe u v w

namespace TopComb

namespace GluingData

namespace LinkSimplex

variable {S : GluingData.{u}} {v : S.Simplex 0} {k : ℕ}

/-- The simplex spanned by `v` and a `k`-simplex of the link of `v`, in dimension `k + 1`. -/
def span (c : LinkSimplex v k) : S.Simplex (k + 1) := c.total

/-- The place of the vertex `v` in the simplex `c.span`. -/
def spot (c : LinkSimplex v k) : Fin (k + 2) := c.pos 0

theorem vertex_span_spot (c : LinkSimplex v k) : vertex c.span c.spot = v := c.vertex_total_pos

theorem ext_span {c d : LinkSimplex v k} (hp : c.spot = d.spot) (ht : c.span = d.span) : c = d := by
  refine ext_total ?_ ht
  ext i : 1
  rw [Subsingleton.elim (α := Fin 1) i 0]
  exact hp

theorem exists_span_eq (i : Fin (k + 2)) (τ : S.Simplex (k + 1)) (h : vertex τ i = v) :
    ∃ c : LinkSimplex v k, c.spot = i ∧ c.span = τ := exists_of_vertex i τ h

/-- The places of the further vertices. -/
theorem complFace_pos_eq (c : LinkSimplex v k) (j : Fin (k + 1)) :
    (complFace c.pos j : Fin (k + 2)) = c.spot.succAbove j := by
  have h : Fin.succAboveOrderEmb c.spot = complFace c.pos :=
    eq_complFace fun i j h ↦ Fin.succAbove_ne c.spot j (h.trans
      (congrArg c.pos (Subsingleton.elim (α := Fin 1) i 0)))
  exact (DFunLike.congr_fun h j).symm

/-- The face of `c.span` opposite to `v`. -/
theorem rest_eq_face (c : LinkSimplex v k) :
    c.rest = face (SimplexCategory.δ c.spot) c.span := by
  rw [rest_eq, faceEmb_eq_face]
  refine face_eq_of_eq ?_ _
  ext j : 3
  exact c.complFace_pos_eq j

/-- An order embedding that misses `i` is the face map `Fin.succAbove i`. -/
theorem eq_succAboveOrderEmb {n : ℕ} (h : Fin (n + 1) ↪o Fin (n + 2)) (i : Fin (n + 2))
    (hi : ∀ a, h a ≠ i) : h = Fin.succAboveOrderEmb i := by
  have hc : ({i}ᶜ : Finset (Fin (n + 2))).card = n + 1 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
    rfl
  rw [Finset.orderEmbOfFin_unique' hc (f := h) fun a ↦ by simpa using hi a,
    Finset.orderEmbOfFin_unique' hc (f := Fin.succAboveOrderEmb i) fun a ↦ by simp]

/-- The faces of a simplex of the link as a trisp. -/
theorem face_δ_eq (c : LinkSimplex v (k + 1)) (j : Fin (k + 2)) :
    face (S := link v) (SimplexCategory.δ j) c = c.restrict (Fin.succAboveOrderEmb j) := by
  refine (face_eq_of_eq (S := link v) (g := SimplexCategory.mkHom
    (Fin.succAboveOrderEmb j).toOrderHom) (by ext; rfl) c).trans
      ((faceEmb_eq_face (S := link v) _ c).symm.trans ?_)
  rfl

/-- **The faces of the simplex spanned by `v` and a simplex of the link**, except the one opposite
to `v`, are spanned by `v` and the faces of the simplex of the link. -/
theorem face_span (c : LinkSimplex v (k + 1)) (j : Fin (k + 2)) :
    face (SimplexCategory.δ (c.spot.succAbove j)) c.span =
        (c.restrict (Fin.succAboveOrderEmb j)).span ∧
      (c.spot.succAbove j).succAbove (c.restrict (Fin.succAboveOrderEmb j)).spot = c.spot := by
  obtain ⟨h, h₁, h₂, h₃⟩ := exists_restrict (Fin.succAboveOrderEmb j) c
  have h₂' : h (c.restrict (Fin.succAboveOrderEmb j)).spot = c.spot := DFunLike.congr_fun h₂ 0
  have hh : h = Fin.succAboveOrderEmb (c.spot.succAbove j) := by
    refine eq_succAboveOrderEmb h _ fun a ha ↦ ?_
    by_cases hs : a = (c.restrict (Fin.succAboveOrderEmb j)).spot
    · rw [hs, h₂'] at ha
      exact Fin.succAbove_ne _ _ ha.symm
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hs
      rw [← complFace_pos_eq] at ha
      have h₃' := DFunLike.congr_fun h₃ b
      change h (complFace (c.restrict (Fin.succAboveOrderEmb j)).pos b) =
        complFace c.pos (j.succAbove b) at h₃'
      rw [ha, complFace_pos_eq] at h₃'
      exact Fin.succAbove_ne j b (Fin.succAbove_right_injective h₃'.symm)
  refine ⟨?_, ?_⟩
  · refine Eq.trans (Eq.symm ?_) h₁.symm
    rw [hh]
    refine (faceEmb_eq_face _ _).trans (face_eq_of_eq ?_ _)
    ext
    rfl
  · exact (DFunLike.congr_fun hh _).symm.trans h₂'

/-- The sign `(-1)^{i+k+1}` of a `k`-simplex of the link of `v`, if `v` has the place `i` in the
simplex spanned by both. -/
def sign (c : LinkSimplex v k) : ℤ := (-1) ^ ((c.spot : ℕ) + k + 1)

theorem sign_mul_sign (c : LinkSimplex v k) : c.sign * c.sign = 1 := by
  rw [sign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

theorem neg_one_pow_mul_sign (c : LinkSimplex v (k + 1)) (j : Fin (k + 2)) :
    (-1) ^ (c.spot.succAbove j : ℕ) * c.sign =
      (c.restrict (Fin.succAboveOrderEmb j)).sign * (-1) ^ (j : ℕ) := by
  have h := congrArg Fin.val (c.face_span j).2
  rw [sign, sign, ← pow_add, ← pow_add]
  rcases lt_or_ge j.castSucc c.spot with hj | hj
  · have hj' : (c.spot.succAbove j : ℕ) = j := by rw [Fin.succAbove_of_castSucc_lt _ _ hj]; rfl
    have h' : ((c.restrict (Fin.succAboveOrderEmb j)).spot : ℕ) + 1 = c.spot := by
      rw [Fin.lt_def, Fin.val_castSucc] at hj
      rcases lt_or_ge (c.restrict (Fin.succAboveOrderEmb j)).spot.castSucc
        (c.spot.succAbove j) with h₁ | h₁
      · rw [Fin.succAbove_of_castSucc_lt _ _ h₁, Fin.val_castSucc] at h
        rw [Fin.lt_def, Fin.val_castSucc] at h₁
        lia
      · rwa [Fin.succAbove_of_le_castSucc _ _ h₁, Fin.val_succ] at h
    rw [hj', ← h', show (j : ℕ) + ((c.restrict (Fin.succAboveOrderEmb j)).spot + 1 + (k + 1) + 1) =
      ((c.restrict (Fin.succAboveOrderEmb j)).spot : ℕ) + k + 1 + j + 2 by ring, pow_add _ _ 2,
      neg_one_sq, mul_one]
  · have hj' : (c.spot.succAbove j : ℕ) = j + 1 := by
      rw [Fin.succAbove_of_le_castSucc _ _ hj]
      rfl
    have h' : ((c.restrict (Fin.succAboveOrderEmb j)).spot : ℕ) = c.spot := by
      rw [Fin.le_def, Fin.val_castSucc] at hj
      rcases lt_or_ge (c.restrict (Fin.succAboveOrderEmb j)).spot.castSucc
        (c.spot.succAbove j) with h₁ | h₁
      · rwa [Fin.succAbove_of_castSucc_lt _ _ h₁, Fin.val_castSucc] at h
      · rw [Fin.succAbove_of_le_castSucc _ _ h₁, Fin.val_succ] at h
        rw [Fin.le_def, Fin.val_castSucc] at h₁
        lia
    rw [hj', h', show (j : ℕ) + 1 + ((c.spot : ℕ) + (k + 1) + 1) =
      (c.spot : ℕ) + k + 1 + j + 2 by ring, pow_add _ _ 2, neg_one_sq, mul_one]

end LinkSimplex

end GluingData

open GluingData

/-! ### Cochains of gluing data -/

section Gluing

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M] (S : GluingData.{u})

/-- The cochains of degree `n` of the trisp of gluing data `S` are the functions on the
`n`-simplices of `S`. -/
def gluingCellEquiv (n : ℕ) : cellFunctions R M S.toSSet ⊥ n ≃ₗ[R] (S.Simplex n → M) :=
  cellFunctionsEquiv R M ⊥ n ≪≫ₗ LinearEquiv.funCongrLeft R M
    ((nonDegenerateEquiv n).trans (Equiv.subtypeEquivRight fun _ ↦
      (and_iff_left (Set.notMem_empty _)).symm))

variable {R M S}

theorem gluingCellEquiv_apply {n : ℕ} (φ : cellFunctions R M S.toSSet ⊥ n) (s : S.Simplex n) :
    gluingCellEquiv R M S n φ s = φ.1 (ofSimplex s) := rfl

theorem gluingCellEquiv_symm_apply {n : ℕ} (f : S.Simplex n → M) (s : S.Simplex n) :
    ((gluingCellEquiv R M S n).symm f).1 (ofSimplex s) = f s :=
  (gluingCellEquiv_apply _ s).symm.trans
    (congrFun ((gluingCellEquiv R M S n).apply_symm_apply f) s)

theorem gluingCell_ext {n : ℕ} {φ ψ : cellFunctions R M S.toSSet ⊥ n}
    (h : ∀ s : S.Simplex n, φ.1 (ofSimplex s) = ψ.1 (ofSimplex s)) : φ = ψ :=
  (gluingCellEquiv R M S n).injective (funext h)

theorem gluing_d_apply {n : ℕ} (φ : cellFunctions R M S.toSSet ⊥ n) (s : S.Simplex (n + 1)) :
    ((cellCochains R M S.toSSet ⊥).d n (n + 1) φ : cellFunctions R M S.toSSet ⊥ (n + 1)).1
      (ofSimplex s) = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        φ.1 (ofSimplex (GluingData.face (SimplexCategory.δ i) s)) := by
  rw [cellCochains_d_apply]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun x ↦ (-1 : ℤ) ^ (i : ℕ) • φ.1 x)
    (toSSet_map_ofSimplex (SimplexCategory.δ i) s)

end Gluing

/-! ### The chain map to the cochains of a link -/

section Pair

variable {X : SSet.{u}} [IsTrisp X]

/-- A subcomplex `Y` of a trisp `X` such that a simplex belongs to `Y` if all its vertices do, and
such that every edge of `X` has an end in `Y`. -/
structure HasIsolatedComplement (Y : X.Subcomplex) : Prop where
  /-- A simplex with all vertices in `Y` belongs to `Y`. -/
  mem_of_vertices : ∀ (n : ℕ) (s : (gluingData X).Simplex n),
    (∀ i, val (GluingData.vertex s i) ∈ Y.obj (op ⦋0⦌)) → val s ∈ Y.obj (op ⦋n⦌)
  /-- Every edge has an end in `Y`. -/
  edge : ∀ e : (gluingData X).Simplex 1,
    val (GluingData.vertex e 0) ∈ Y.obj (op ⦋0⦌) ∨ val (GluingData.vertex e 1) ∈ Y.obj (op ⦋0⦌)

/-- The vertices of a trisp `X` that do not belong to the subcomplex `Y`. -/
abbrev VerticesOutside (Y : X.Subcomplex) : Type u :=
  {v : (gluingData X).Simplex 0 // val v ∉ Y.obj (op ⦋0⦌)}

variable {Y : X.Subcomplex}

theorem HasIsolatedComplement.eq_of_notMem (hY : HasIsolatedComplement Y) {n : ℕ}
    (s : (gluingData X).Simplex n) {i j : Fin (n + 1)}
    (hi : val (GluingData.vertex s i) ∉ Y.obj (op ⦋0⦌))
    (hj : val (GluingData.vertex s j) ∉ Y.obj (op ⦋0⦌)) : i = j := by
  by_contra hij
  obtain ⟨g, a, b, hab, rfl, rfl⟩ := exists_edge hij
  rw [← vertex_faceEmb] at hi hj
  rcases hY.edge (faceEmb g s) with h | h
  · by_cases ha : a = 0
    · exact hi (ha ▸ h)
    · exact hj ((show b = 0 by lia) ▸ h)
  · by_cases ha : a = 1
    · exact hi (ha ▸ h)
    · exact hj ((show b = 1 by lia) ▸ h)

theorem vertex_mem_of_mem {n : ℕ} {s : (gluingData X).Simplex n} (hs : val s ∈ Y.obj (op ⦋n⦌))
    (i : Fin (n + 1)) : val (GluingData.vertex s i) ∈ Y.obj (op ⦋0⦌) := by
  rw [val_vertex]
  exact Y.map _ hs

theorem HasIsolatedComplement.exists_vertex (hY : HasIsolatedComplement Y) {n : ℕ}
    {s : (gluingData X).Simplex n} (hs : val s ∉ Y.obj (op ⦋n⦌)) :
    ∃ i, val (GluingData.vertex s i) ∉ Y.obj (op ⦋0⦌) := by
  by_contra! h
  exact hs (hY.mem_of_vertices n s h)

/-- The face of a simplex opposite to its vertex outside `Y` belongs to `Y`. -/
theorem HasIsolatedComplement.face_mem (hY : HasIsolatedComplement Y) {n : ℕ}
    {s : (gluingData X).Simplex (n + 1)} {i : Fin (n + 2)}
    (hi : val (GluingData.vertex s i) ∉ Y.obj (op ⦋0⦌)) : X.δ i (val s) ∈ Y.obj (op ⦋n⦌) := by
  rw [show X.δ i (val s) = val (GluingData.face (SimplexCategory.δ i) s) from (val_face _ s).symm]
  refine hY.mem_of_vertices n _ fun j ↦ ?_
  rw [vertex_face]
  by_contra hj
  exact Fin.succAbove_ne i j (hY.eq_of_notMem s hj hi)

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M]

/-- The components of the chain map from `C*(X, Y)` to the augmented cochains of the link of a
vertex. -/
def linkCochainMapF (Y : X.Subcomplex) (v : (gluingData X).Simplex 0) (n : ℕ) :
    (cellCochains R M X Y).X n →ₗ[R] (augCellCochains R M (link v).toSSet).X n :=
  match n with
  | 0 => ((LinearMap.funLeft R M fun _ : PUnit.{u + 1} ↦ val v) ∘ₗ
      (cellFunctions R M X Y 0).subtype :)
  | k + 1 => (gluingCellEquiv R M (link v) k).symm.toLinearMap ∘ₗ
      (LinearMap.pi fun c : LinkSimplex v k ↦
        (c.sign • LinearMap.proj (val c.span) : (X _⦋k + 1⦌ → M) →ₗ[R] M)) ∘ₗ
          (cellFunctions R M X Y (k + 1)).subtype

variable {R M}

theorem linkCochainMapF_zero (v : (gluingData X).Simplex 0) (φ : cellFunctions R M X Y 0)
    (x : PUnit.{u + 1}) : (linkCochainMapF R M Y v 0 φ : PUnit.{u + 1} → M) x = φ.1 (val v) := rfl

theorem linkCochainMapF_succ (v : (gluingData X).Simplex 0) {k : ℕ}
    (φ : cellFunctions R M X Y (k + 1)) (c : LinkSimplex v k) :
    (linkCochainMapF R M Y v (k + 1) φ : cellFunctions R M (link v).toSSet ⊥ k).1
      (ofSimplex (S := link v) (n := k) c) = c.sign • φ.1 (val c.span) :=
  gluingCellEquiv_symm_apply (S := link v) _ _

variable (R M) in
/-- **The chain map from the relative cochains to the cochains of a link**: for a cochain `φ` of
degree `n` and an `(n-1)`-simplex `τ` of the link of `v`, the value on `τ` is `(-1)^{i+n} φ(σ)`,
where `σ` is the simplex spanned by `v` and `τ`, and `i` is the place of `v` in `σ`. In degree `0`
it is the value of `φ` at `v`. -/
def linkCochainMap (hY : HasIsolatedComplement Y) (v : VerticesOutside Y) :
    cellCochains R M X Y ⟶ augCellCochains R M (link v.1).toSSet where
  f n := ModuleCat.ofHom (linkCochainMapF R M Y v.1 n)
  comm' := by
    rintro n _ rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
    change cellFunctions R M X Y n at φ
    cases n with
    | zero =>
      refine gluingCell_ext (S := link v.1) fun c ↦ ?_
      change LinkSimplex v.1 0 at c
      refine Eq.trans ?_ (linkCochainMapF_succ v.1 _ c).symm
      change φ.1 (val v.1) = _
      refine Eq.trans ?_ (congrArg (c.sign • ·) (cellCochains_d_apply R 0 φ (val c.span)).symm)
      rw [Fin.sum_univ_two]
      have h₀ : φ.1 (X.δ c.spot (val c.span)) = 0 := φ.2.2 _ (hY.face_mem (by
        rw [c.vertex_span_spot]
        exact v.2))
      have h₁ (i : Fin 2) (hi : i ≠ c.spot) : φ.1 (X.δ i (val c.span)) = φ.1 (val v.1) := by
        refine congrArg φ.1 ?_
        refine (val_face _ _).symm.trans (congrArg val (Eq.trans ?_ c.vertex_span_spot))
        refine face_eq_of_eq ?_ _
        ext a : 3
        change i.succAbove a = c.spot
        obtain rfl := Subsingleton.elim (α := Fin 1) a 0
        have := Fin.succAbove_ne i 0
        lia
      rcases (show c.spot = 0 ∨ c.spot = 1 by lia) with h | h
      · rw [h₁ 1 (by lia), ← h, h₀, LinkSimplex.sign, h]
        simp
      · rw [h₁ 0 (by lia), ← h, h₀, LinkSimplex.sign, h]
        simp
    | succ k =>
      refine gluingCell_ext (S := link v.1) fun c ↦ ?_
      change LinkSimplex v.1 (k + 1) at c
      refine Eq.trans ?_ (linkCochainMapF_succ v.1 _ c).symm
      refine (gluing_d_apply (S := link v.1) (linkCochainMapF R M Y v.1 (k + 1) φ :
        cellFunctions R M (link v.1).toSSet ⊥ k) c).trans ?_
      refine Eq.trans ?_
        (congrArg (c.sign • ·) (cellCochains_d_apply R (k + 1) φ (val c.span)).symm)
      dsimp only
      rw [Fin.sum_univ_succAbove _ c.spot,
        φ.2.2 _ (hY.face_mem (by rw [c.vertex_span_spot]; exact v.2)), smul_zero, zero_add,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinkSimplex.face_δ_eq, linkCochainMapF_succ, smul_smul, smul_smul, mul_comm c.sign,
        c.neg_one_pow_mul_sign, mul_comm]
      congr 2
      exact congrArg φ.1 ((congrArg val (c.face_span j).1).symm.trans (val_face _ _))

theorem linkCochainMap_f_apply (hY : HasIsolatedComplement Y) (v : VerticesOutside Y) (n : ℕ)
    (φ : (cellCochains R M X Y).X n) :
    (linkCochainMap R M hY v).f n φ = linkCochainMapF R M Y v.1 n φ := rfl

omit [IsTrisp X] in
theorem cellFunctionsEquiv_symm_coe {n : ℕ} (ψ : CellsOutside Y n → M) (σ : CellsOutside Y n) :
    ((cellFunctionsEquiv R M Y n).symm ψ).1 σ.1 = ψ σ :=
  congrFun ((cellFunctionsEquiv R M Y n).apply_symm_apply ψ) σ

/-- **The relative cochains as a product over links**: in every degree the maps to the augmented
cochains of the links of the vertices outside `Y` identify `C*(X, Y)` with their product. -/
theorem bijective_linkCochainMap (hY : HasIsolatedComplement Y) (n : ℕ) :
    Function.Bijective fun (φ : (cellCochains R M X Y).X n) v ↦
      (linkCochainMap R M hY v).f n φ := by
  have hinj (φ : cellFunctions R M X Y n) (h : ∀ v : VerticesOutside Y,
      linkCochainMapF R M Y v.1 n φ = 0) : φ = 0 := by
    refine (cellFunctionsEquiv R M Y n).injective (funext fun σ ↦ ?_)
    change φ.1 σ.1 = 0
    obtain ⟨σ, hσ, hσ'⟩ := σ
    let s : (gluingData X).Simplex n := ofNonDegenerate σ hσ
    obtain ⟨i, hi⟩ := hY.exists_vertex (s := s) hσ'
    cases n with
    | zero => exact congrFun (h ⟨s, hσ'⟩) PUnit.unit
    | succ k =>
      obtain ⟨c, -, hc⟩ := LinkSimplex.exists_span_eq i s rfl
      have := (linkCochainMapF_succ _ φ c).symm.trans
        (congrArg (fun ψ : cellFunctions R M (link _).toSSet ⊥ k ↦
          ψ.1 (ofSimplex (S := link _) (n := k) c)) (h ⟨_, hi⟩))
      replace this : c.sign • c.sign • φ.1 (val c.span) = c.sign • (0 : M) :=
        congrArg (fun m : M ↦ c.sign • m) this
      rw [smul_smul, c.sign_mul_sign, one_smul, hc] at this
      exact this.trans (smul_zero _)
  constructor
  · intro φ ψ h
    refine sub_eq_zero.1 (hinj _ fun v ↦ ?_)
    exact (map_sub (linkCochainMapF R M Y v.1 n) _ _).trans (sub_eq_zero.2 (congrFun h v))
  · intro ψ
    cases n with
    | zero =>
      refine ⟨(cellFunctionsEquiv R M Y 0).symm fun σ ↦
        (ψ ⟨ofNonDegenerate σ.1 σ.2.1, σ.2.2⟩ : PUnit.{u + 1} → M) PUnit.unit, ?_⟩
      refine funext fun v ↦ funext fun x ↦ ?_
      exact cellFunctionsEquiv_symm_coe (R := R) (fun σ : CellsOutside Y 0 ↦
        (ψ ⟨ofNonDegenerate σ.1 σ.2.1, σ.2.2⟩ : PUnit.{u + 1} → M) PUnit.unit)
        (⟨val v.1, val_mem_nonDegenerate v.1, v.2⟩ : CellsOutside Y 0)
    | succ k =>
      have hex (σ : CellsOutside Y (k + 1)) :
          ∃ (v : VerticesOutside Y) (c : LinkSimplex v.1 k), val c.span = σ.1 := by
        obtain ⟨σ, hσ, hσ'⟩ := σ
        obtain ⟨i, hi⟩ := hY.exists_vertex (s := ofNonDegenerate σ hσ) hσ'
        obtain ⟨c, -, hc⟩ := LinkSimplex.exists_span_eq i (ofNonDegenerate σ hσ) rfl
        exact ⟨⟨_, hi⟩, c, congrArg val hc⟩
      choose v c hc using hex
      refine ⟨(cellFunctionsEquiv R M Y (k + 1)).symm fun σ ↦ (c σ).sign •
        (ψ (v σ) : cellFunctions R M (link (v σ).1).toSSet ⊥ k).1
          (ofSimplex (S := link (v σ).1) (n := k) (c σ)), ?_⟩
      refine funext fun w ↦ gluingCell_ext (S := link w.1) fun d ↦ ?_
      change LinkSimplex w.1 k at d
      refine (linkCochainMapF_succ w.1 _ d).trans ?_
      have hd : val d.span ∉ Y.obj (op ⦋k + 1⦌) := fun h ↦ w.2 (by
        rw [← d.vertex_span_spot]
        exact vertex_mem_of_mem h _)
      let σ : CellsOutside Y (k + 1) := ⟨val d.span, val_mem_nonDegenerate _, hd⟩
      refine (congrArg (d.sign • ·) (cellFunctionsEquiv_symm_coe (R := R) _ σ)).trans ?_
      have hspan : (c σ).span = d.span := val_injective (hc σ)
      have key : ∀ (v' : VerticesOutside Y) (c' : LinkSimplex v'.1 k), c'.span = d.span →
          d.sign • c'.sign • (ψ v' : cellFunctions R M (link v'.1).toSSet ⊥ k).1
            (ofSimplex (S := link v'.1) (n := k) c') =
              (ψ w : cellFunctions R M (link w.1).toSSet ⊥ k).1
                (ofSimplex (S := link w.1) (n := k) d) := by
        intro v' c' h
        have hs : c'.spot = d.spot := hY.eq_of_notMem d.span
          (by rw [← h, c'.vertex_span_spot]; exact v'.2) (by rw [d.vertex_span_spot]; exact w.2)
        obtain rfl : v' = w := Subtype.ext (by
          rw [← c'.vertex_span_spot, ← d.vertex_span_spot, h, hs])
        obtain rfl := LinkSimplex.ext_span hs h
        rw [smul_smul, c'.sign_mul_sign, one_smul]
      exact key _ _ hspan

variable (R M) in
/-- **The relative cohomology as a product over links**: `Hⁿ(X, Y; M)` is the product of the
groups `H̃^{n-1}(lk v; M)` over the vertices `v` of `X` that do not belong to `Y`. -/
def relativeCohomologyLinkEquiv (hY : HasIsolatedComplement Y) (n : ℕ) :
    (cellCochains R M X Y).homology n ≃ₗ[R]
      ∀ v : VerticesOutside Y, augCellCohomology R M (link v.1).toSSet (n - 1) :=
  homologyPiEquiv (linkCochainMap R M hY) (bijective_linkCochainMap hY) n ≪≫ₗ
    LinearEquiv.piCongrRight fun v ↦
      (augCellCohomologyNatEquiv R M (link v.1).toSSet (sub_add_cancel _ _)).symm

end Pair

/-! ### Stars -/

section Star

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M] {S : GluingData.{u}}
  {v : S.Simplex 0}

/-- The faces of the simplex opposite to `v`. -/
theorem GluingData.LinkSimplex.face_rest {k : ℕ} (c : LinkSimplex v (k + 1)) (j : Fin (k + 2)) :
    GluingData.face (SimplexCategory.δ j) c.rest =
      (c.restrict (Fin.succAboveOrderEmb j)).rest := by
  rw [c.rest_restrict, faceEmb_eq_face]
  exact face_eq_of_eq (by ext; rfl) _

variable {M} in
open Classical in
/-- A cochain with the coboundary `φ`, if `φ` is a cocycle: on the face opposite to `v` of a simplex
`σ` with the vertex `v` at the place `i` its value is `(-1)^i φ(σ)`, and it vanishes on the
simplices with the vertex `v`. -/
def starPrimitive (v : S.Simplex 0) {k : ℕ} (φ : cellFunctions R M S.toSSet ⊥ (k + 1)) :
    cellFunctions R M S.toSSet ⊥ k :=
  (gluingCellEquiv R M S k).symm fun s ↦
    if h : ∃ c : LinkSimplex v k, c.rest = s then
      (-1 : ℤ) ^ (h.choose.spot : ℕ) • φ.1 (ofSimplex h.choose.span) else 0

variable {R M}

theorem starPrimitive_rest (h : IsStarOf v) {k : ℕ} (φ : cellFunctions R M S.toSSet ⊥ (k + 1))
    (c : LinkSimplex v k) : (starPrimitive R v φ).1 (ofSimplex c.rest) =
      (-1 : ℤ) ^ (c.spot : ℕ) • φ.1 (ofSimplex c.span) := by
  have hc : ∃ d : LinkSimplex v k, d.rest = c.rest := ⟨c, rfl⟩
  refine (gluingCellEquiv_symm_apply _ _).trans ((dite_eq_left hc).trans ?_)
  rw [show hc.choose = c from h.injective k hc.choose_spec]

theorem starPrimitive_eq_zero (h : IsStarOf v) {k : ℕ} (φ : cellFunctions R M S.toSSet ⊥ (k + 1))
    {s : S.Simplex k} {i : Fin (k + 1)} (hi : GluingData.vertex s i = v) :
    (starPrimitive R v φ).1 (ofSimplex s) = 0 := by
  refine (gluingCellEquiv_symm_apply _ _).trans (dite_eq_right ?_)
  rintro ⟨c, rfl⟩
  exact c.rest_vertex_ne h.eq_of_vertex i hi

/-- In the star of a vertex a cocycle of positive degree is a coboundary. -/
theorem cellCochains_d_starPrimitive (h : IsStarOf v) {k : ℕ}
    (φ : cellFunctions R M S.toSSet ⊥ (k + 1))
    (hφ : (cellCochains R M S.toSSet ⊥).d (k + 1) (k + 2) φ = 0) :
    (cellCochains R M S.toSSet ⊥).d k (k + 1) (starPrimitive R v φ) = φ := by
  refine gluingCell_ext fun s ↦ ?_
  refine (gluing_d_apply _ s).trans ?_
  by_cases hs : ∃ i, GluingData.vertex s i = v
  · obtain ⟨i, hi⟩ := hs
    obtain ⟨c, rfl, rfl⟩ := LinkSimplex.exists_span_eq i s hi
    rw [Fin.sum_univ_succAbove _ c.spot, Finset.sum_eq_zero, add_zero, ← c.rest_eq_face,
      starPrimitive_rest h, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    intro j _
    refine (congrArg _ ?_).trans (smul_zero _)
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne c.spot j).symm
    refine starPrimitive_eq_zero h φ (i := a) ?_
    rw [vertex_face]
    exact (congrArg _ ha).trans hi
  · obtain ⟨c, rfl⟩ : ∃ c : LinkSimplex v (k + 1), c.rest = s :=
      h.exists_eq _ s fun i hi ↦ hs ⟨i, hi⟩
    have key : ((cellCochains R M S.toSSet ⊥).d (k + 1) (k + 2) φ :
        cellFunctions R M S.toSSet ⊥ (k + 2)).1 (ofSimplex c.span) = 0 := by
      rw [hφ]
      rfl
    rw [gluing_d_apply, Fin.sum_univ_succAbove _ c.spot, ← c.rest_eq_face, add_eq_zero_iff_neg_eq]
      at key
    have key' := congrArg (fun m : M ↦ (-1 : ℤ) ^ ((c.spot : ℕ) + 1) • m) key
    have hsign : (-1 : ℤ) ^ ((c.spot : ℕ) + 1) * -(-1) ^ (c.spot : ℕ) = 1 := by
      rw [pow_succ, mul_neg_one, neg_mul_neg, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [← neg_smul, smul_smul, hsign, one_smul, Finset.smul_sum] at key'
    rw [key']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [c.face_rest, starPrimitive_rest h, (c.face_span j).1, smul_smul, smul_smul]
    congr 1
    have hj := c.neg_one_pow_mul_sign j
    rw [LinkSimplex.sign, LinkSimplex.sign] at hj
    have h₁ : (-1 : ℤ) ^ (k + 1) * (-1) ^ (k + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination (exp := 1) (-1 : ℤ) ^ (k + 1) * hj.symm +
      ((-1 : ℤ) ^ (c.spot + 1 : ℕ) * (-1) ^ (c.spot.succAbove j : ℕ) -
        (-1) ^ (j : ℕ) * (-1) ^ ((c.restrict (Fin.succAboveOrderEmb j)).spot : ℕ)) * h₁

variable (R M) in
/-- **The reduced cohomology of a star vanishes**, for all coefficients. -/
theorem subsingleton_augCellCohomology_of_isStarOf (h : IsStarOf v) (d : ℤ) :
    Subsingleton (augCellCohomology R M S.toSSet d) := by
  by_cases hd : d < -1
  · exact subsingleton_augCellCohomology_of_lt R M S.toSSet hd
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d + 1 by lia)
  suffices Subsingleton ((augCellCochains R M S.toSSet).homology n) from
    (augCellCohomologyNatEquiv R M S.toSSet hn).injective.subsingleton
  match n with
  | 0 =>
    refine subsingleton_homology_of_exact _ CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)
      fun x hx ↦ ⟨0, ?_⟩
    refine (map_zero _).trans (funext fun _ ↦ ?_)
    exact (congrArg (fun φ : cellFunctions R M S.toSSet ⊥ 0 ↦ φ.1 (ofSimplex v)) hx).symm
  | 1 =>
    refine subsingleton_homology_of_exact _ (CochainComplex.prev_nat_succ 0)
      (CochainComplex.next ℕ 1) fun φ hφ ↦ ?_
    change cellFunctions R M S.toSSet ⊥ 0 at φ
    refine ⟨fun _ ↦ φ.1 (ofSimplex v), gluingCell_ext fun s ↦ ?_⟩
    change φ.1 (ofSimplex v) = φ.1 (ofSimplex s)
    by_cases hs : s = v
    · rw [hs]
    have hv (t : S.Simplex 0) (i : Fin 1) : GluingData.vertex t i = t := by
      refine (face_eq_of_eq ?_ _).trans (face_id t)
      ext a : 3
      exact Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨c, rfl⟩ : ∃ c : LinkSimplex v 0, c.rest = s :=
      h.exists_eq _ s fun i hi ↦ hs ((hv s i).symm.trans hi)
    have key : ((cellCochains R M S.toSSet ⊥).d 0 1 φ :
        cellFunctions R M S.toSSet ⊥ 1).1 (ofSimplex c.span) = 0 :=
      congrArg (fun ψ : cellFunctions R M S.toSSet ⊥ 1 ↦ ψ.1 (ofSimplex c.span)) hφ
    rw [gluing_d_apply, Fin.sum_univ_two] at key
    have h₁ (i : Fin 2) (hi : i ≠ c.spot) : GluingData.face (SimplexCategory.δ i) c.span = v := by
      refine Eq.trans (face_eq_of_eq ?_ _) c.vertex_span_spot
      ext a : 3
      change i.succAbove a = c.spot
      obtain rfl := Subsingleton.elim (α := Fin 1) a 0
      have := Fin.succAbove_ne i 0
      lia
    have h₂ := c.rest_eq_face
    rcases (show c.spot = 0 ∨ c.spot = 1 by lia) with h | h
    · rw [h₁ 1 (by lia), ← h, ← h₂] at key
      exact (sub_eq_zero.1 (by simpa [← sub_eq_add_neg, h] using key)).symm
    · rw [h₁ 0 (by lia), ← h, ← h₂] at key
      exact sub_eq_zero.1 (by simpa [← sub_eq_add_neg, h] using key)
  | k + 2 =>
    exact subsingleton_homology_of_exact _ (CochainComplex.prev_nat_succ (k + 1))
      (CochainComplex.next ℕ (k + 2)) fun φ hφ ↦
        ⟨starPrimitive R v φ, cellCochains_d_starPrimitive h φ hφ⟩

end Star

end TopComb
