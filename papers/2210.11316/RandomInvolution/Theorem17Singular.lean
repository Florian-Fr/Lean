module

public import RandomInvolution.Theorem17
public import RandomInvolution.ZtildeHomology
public import RandomInvolution.Connectivity
public import TopComb.Simplicial.Homology.Bridge
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

/-!
# Theorem 17 for the singular homology of `|Z̃(G)|`

* `zt_eq_ztFaces`: the face family `zt G` of `PiComplex.lean` is `ztFaces G` of
  `ZtildeHomology.lean`;
* `ztCx G`: `Z̃(G)` as an abstract simplicial complex on the lexicographically ordered signed
  vertices, with `cxFaces (ztCx G) = zt G` and `|Z̃(G)| ≃ₜ |ztCx G|` (`ztildeHomeomorphLex`);
* `subsingleton_homology_iff_hZero`: `H_{m+1}(|Z̃(G)|; R) = 0` (singular homology) iff
  `SetChain.HZero R (zt G) (m + 1)`, for a commutative ring `R`;
* `theorem_9_4_singular`: Theorem 9 (4) for the singular homology of `|Z̃(G)|` over `ℚ` and `ℤ`;
* `theorem_17`: for `d ≥ 1` and `0 < α < 1/d`, with overwhelming probability the singular
  homology `H_{2d}(|Z̃(G)|; ℚ)` and `H_{2d-1}(|Z̃(G)|; ℚ)` vanish (Theorem 17; the paper states
  the second for `α < 1/(d + 1)`, `theorem_17`; both hold for `α < 1/d`, `theorem_17_of_lt`).
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace RandomInvolution

open TopComb TopComb.SetChain CategoryTheory TopComb.RandomGraph

variable {V : Type}

theorem mem_ztFaces_iff (G : SimpleGraph V) (s : Finset (Lex (Signed.Label V))) :
    s ∈ ztFaces G ↔ ∀ i ∈ unlex s, ∀ j ∈ unlex s, sepRel G i j :=
  (pairwise_sepRel_iff G (unlex s)).symm

variable [Fintype V] [LinearOrder V] (G : SimpleGraph V)

omit [Fintype V] in
theorem unlex_image_toLex (t : Finset (Signed.Label V)) : unlex (t.image toLex) = t := by
  ext x; simp [unlex]

omit [Fintype V] in
theorem image_toLex_unlex (s : Finset (Lex (Signed.Label V))) : (unlex s).image toLex = s := by
  ext x
  simp only [unlex, Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa using hz
  · intro h
    exact ⟨ofLex x, ⟨x, h, rfl⟩, rfl⟩

theorem pl_eq_toLeft (s : Finset (V ⊕ₗ V)) : pl s = (unlex s).toLeft := by
  ext a
  rw [pl, Finset.mem_filter, Finset.mem_toLeft]
  simp [unlex, ip]

theorem mi_eq_toRight (s : Finset (V ⊕ₗ V)) : mi s = (unlex s).toRight := by
  ext a
  rw [mi, Finset.mem_filter, Finset.mem_toRight]
  simp [unlex, im]

theorem zt_eq_ztFaces : zt G = ztFaces G := by
  ext s
  change InZt G (pl s) (mi s) ↔ IsSplitFace G (unlex s).toLeft (unlex s).toRight
  rw [pl_eq_toLeft, mi_eq_toRight]
  rfl

/-- The relabelling of the signed vertices by their lexicographic copies. -/
def lexEmb (V : Type) : Signed.Label V ↪ Lex (Signed.Label V) := toLex.toEmbedding

/-- The flag complex `Z̃(G)` of `sepData G`, on the signed vertices. -/
abbrev ztCx₀ : AbstractSimplicialComplex (Signed.Label V) :=
  FlagComplex.complex (sepData G) (sepData_refl G)

/-- `Z̃(G)` as an abstract simplicial complex on `V ⊕ₗ V`. -/
def ztCx : AbstractSimplicialComplex (V ⊕ₗ V) :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex _
    ((ztCx₀ G).toPreAbstractSimplicialComplex.map (lexEmb V)) fun v =>
      ⟨{ofLex v}, (ztCx₀ G).singleton_mem _, by simp [lexEmb]⟩

theorem cxFaces_ztCx : cxFaces (ztCx G) = zt G := by
  rw [zt_eq_ztFaces]
  ext s
  rw [mem_ztFaces_iff]
  constructor
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · simp [unlex]
    · have : unlex (t.image (lexEmb V)) = t := unlex_image_toLex t
      rw [this]
      exact ht.2
  · intro h
    by_cases hs : s = ∅
    · exact Or.inl hs
    · refine Or.inr ⟨unlex s, ⟨?_, h⟩, image_toLex_unlex s⟩
      rw [Finset.nonempty_iff_ne_empty]
      intro h'
      exact hs (by rw [← image_toLex_unlex s, h', Finset.image_empty])

/-- `|Z̃(G)|` is homeomorphic to the realization of `ztCx G`. -/
def ztildeHomeomorphLex : Ztilde G ≃ₜ (ztCx G).Realization :=
  (Homeomorph.setCongr (Ztilde_eq_range G)).trans
    (((ztCx₀ G).realizationHomeomorphRange (Set.toFinite _)).symm.trans
      ((Nerve.realizationHomeomorph _).trans
        ((Nerve.relabelHomeomorph _ (lexEmb V)).trans (Nerve.realizationHomeomorph (ztCx G)).symm)))

/-- The singular homology of `|Z̃(G)|` with coefficients in a commutative ring `R` vanishes in
degree `m + 1` iff the simplicial homology of `zt G` does. -/
theorem subsingleton_homology_iff_hZero (R : Type) [CommRing R] (m : ℕ) :
    Subsingleton (((TauCeti.singularChains R).obj (TopCat.of (Ztilde G))).homology (m + 1)) ↔
      HZero R (zt G) (m + 1) := by
  rw [← cxFaces_ztCx, ← isZero_singularHomology_iff_hZero, ← ModuleCat.isZero_iff_subsingleton,
    ← TauCeti.singularHomologyFunctor_obj_obj]
  exact ⟨fun h => h.of_iso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R)
      (m + 1)).obj (ModuleCat.of R R)).mapIso (TopCat.isoOfHomeo (ztildeHomeomorphLex G))).symm,
    fun h => h.of_iso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R)
      (m + 1)).obj (ModuleCat.of R R)).mapIso (TopCat.isoOfHomeo (ztildeHomeomorphLex G)))⟩

theorem subsingleton_homology_of_hZero {i : ℕ} (hi : 1 ≤ i) (h : HZero ℚ (zt G) i) :
    Subsingleton (((TauCeti.singularChains ℚ).obj (TopCat.of (Ztilde G))).homology i) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  exact (subsingleton_homology_iff_hZero G ℚ m).2 h

variable {α : ℝ} {d : ℕ}

/-- **Theorem 17** of arXiv:2210.11316, extended range: for `d ≥ 1` and `0 < α < 1/d`, with
overwhelming probability the rational singular homology of `|Z̃(G)|` vanishes in degrees `2d` and
`2d - 1`, for `G ∼ G(n, n^{-α})`. -/
theorem theorem_17_of_lt (hd : 1 ≤ d) (hα0 : 0 < α) (hα : α < 1 / d) :
    WOP (pw α) fun _ G =>
      Subsingleton (((TauCeti.singularChains ℚ).obj (TopCat.of (Ztilde G))).homology (2 * d)) ∧
      Subsingleton
        (((TauCeti.singularChains ℚ).obj (TopCat.of (Ztilde G))).homology (2 * d - 1)) :=
  (theorem_17_hZero hd hα0 (one_le_dα_lt hd hα)).mono fun _ G h =>
    ⟨subsingleton_homology_of_hZero G (by omega) h.1,
      subsingleton_homology_of_hZero G (by omega) h.2⟩

/-- **Theorem 17** of arXiv:2210.11316, as printed: for `d ≥ 1` and `0 < α`, if `α < 1/d` then
with overwhelming probability `H_{2d}(|Z̃(G)|; ℚ) = 0`, and if `α < 1/(d + 1)` then with
overwhelming probability `H_{2d-1}(|Z̃(G)|; ℚ) = 0` (rational singular homology). -/
theorem theorem_17 (hd : 1 ≤ d) (hα0 : 0 < α) :
    (α < 1 / d → WOP (pw α) fun _ G =>
      Subsingleton (((TauCeti.singularChains ℚ).obj (TopCat.of (Ztilde G))).homology (2 * d))) ∧
    (α < 1 / (d + 1 : ℕ) → WOP (pw α) fun _ G =>
      Subsingleton
        (((TauCeti.singularChains ℚ).obj (TopCat.of (Ztilde G))).homology (2 * d - 1))) :=
  ⟨fun hα => (theorem_17_of_lt hd hα0 hα).mono fun _ _ h => h.1,
    fun hα => (theorem_17_of_lt hd hα0 (dα_lt_of_lt_succ hd hα)).mono fun _ _ h => h.2⟩

/-- **Theorem 9 (4)** of arXiv:2210.11316 for singular homology. For `1/(d + 1) < α < 1/d`, with
high probability the singular homology `H_{2d+1}(|Z̃(G)|)` of `G ∼ G(n, n^{-α})` is nonzero, with
coefficients in `ℚ` and in `ℤ`. -/
theorem theorem_9_4_singular (hα0 : 0 < α) (hα : α * d < 1) (hα1 : 1 < α * (d + 1)) :
    WHP (pw α) fun _ G =>
      ¬ Subsingleton
          (((TauCeti.singularChains ℚ).obj (TopCat.of (Ztilde G))).homology (2 * d + 1)) ∧
      ¬ Subsingleton
          (((TauCeti.singularChains ℤ).obj (TopCat.of (Ztilde G))).homology (2 * d + 1)) :=
  (theorem_9_4 hα0 hα hα1).mono fun _ G h =>
    ⟨fun hs => h.1 (zt_eq_ztFaces G ▸ (subsingleton_homology_iff_hZero G ℚ (2 * d)).1 hs),
      fun hs => h.2 (zt_eq_ztFaces G ▸ (subsingleton_homology_iff_hZero G ℤ (2 * d)).1 hs)⟩

end RandomInvolution
