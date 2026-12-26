module

public import TopComb.CellShelling.Basic
public import TopComb.OrientedMatroid.FacePoset

/-!
# Tope shellings of oriented matroids

Let `M` be an oriented matroid on a finite set. The covectors of `M` are the cells of a regular cell
decomposition of a sphere; the zero covector is the empty face and the topes are the maximal cells.
Let `B` be a tope. The topes are partially ordered by `R ≤ T` if `sep B R ⊆ sep B T`, where `sep`
is the set of the separating elements. Every linear extension of this order is a shelling, that is,
a recursive coatom ordering of the big face lattice.

The shelling of the boundary of a tope `T` begins with the facets that lie in a pseudosphere that
separates `T` and `B`. It is found along a walk from `T` through `B` to `-T`: the facets of `T` are
listed in the order in which the walk crosses their pseudospheres. For a realizable oriented matroid
this is the idea of the line shellings of Bruggesser and Mani.

## Main results

* `TopComb.CellShelling.exists_isShelling_Iio`: **shellings of the boundary of a covector `T`** that
  begin with the facets that vanish at an element that separates `T` from a given covector.
* `TopComb.CellShelling.isShelling_topes`: **every linear extension of the poset of topes is a
  shelling** of the complex of the covectors.
* `TopComb.CellShelling.isCLShellable_dual_faceLattice`: the dual of the big face lattice is
  CL-shellable.

## References

* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
* H. Bruggesser, P. Mani, *Shellable decompositions of cells and spheres*, Math. Scand. 29 (1971),
  197–205.
-/

@[expose] public section

open Set TopComb.SignVector TopComb.OrientedMatroid TopComb.LexShelling

namespace TopComb.CellShelling

variable {E : Type*} {M : OrientedMatroid E}

theorem notMem_sep_self {X : E → SignType} {e : E} : e ∉ sep X X := by
  rw [sep_self]
  exact notMem_empty e

variable [Finite E]

theorem corank_congr {X Y : E → SignType} (h : zeros X = zeros Y) : M.corank X = M.corank Y := by
  have h1 := M.corank_add_rk X
  have h2 := M.corank_add_rk Y
  rw [h] at h1
  omega

/-- Two facets of a covector `T` that vanish at a common element, where `T` does not vanish, are
equal. -/
theorem eq_of_covBy_of_eq_zero {T X Y : M.Covector} (hX : X ⋖ T) (hY : Y ⋖ T) {e : E}
    (hT : T.1 e ≠ 0) (hXe : X.1 e = 0) (hYe : Y.1 e = 0) : X = Y :=
  Covector.ext (eq_of_facets T.2 Y.2 X.2 hX.le hY.le (corank_eq_of_covBy hX)
    (corank_eq_of_covBy hY) hT hXe hYe)

omit [Finite E] in
/-- A face that is not equal to `T` vanishes at an element where `T` does not. -/
theorem exists_eq_zero_of_not_le {T X Y : M.Covector} (hX : X ≤ T) (hY : Y ≤ T) (h : ¬ X ≤ Y) :
    ∃ e, Y.1 e = 0 ∧ X.1 e ≠ 0 := by
  by_contra! h'
  refine h fun e he => ?_
  have hYe : Y.1 e ≠ 0 := fun h0 => he (h' e h0)
  exact (hX e he).trans (hY e hYe).symm

/-- **A face and a separating element.** Let `C` be a face of `T` that vanishes at an element that
separates `T` and `B`. Then a facet of `T` that contains `C` vanishes at such an element. -/
theorem exists_covBy_of_mem_sep {T C : M.Covector} (hC : C ≤ T) {B : E → SignType}
    (hB : B ∈ M.covectors) (h0 : zeros T.1 = zeros B) {e : E}
    (he : e ∈ sep T.1 (C.1 ∘ₛ B)) :
    ∃ Z : M.Covector, Z ⋖ T ∧ C ≤ Z ∧ (∃ f ∈ sep T.1 B, Z.1 f = 0) ∧
      ∀ f, Z.1 f = 0 → T.1 f ≠ 0 → f ∈ sep T.1 B := by
  have h1 : zeros T.1 ⊆ zeros (C.1 ∘ₛ B) := by
    rw [zeros_comp]
    exact subset_inter (Conforms.zeros_subset hC) h0.le
  obtain ⟨Z, hZ, hCZ, hZT, hr, hz⟩ := exists_facet T.2 (M.comp_mem C.2 hB) h1 hC
    (conforms_comp C.1 B) he
  have hcov : (⟨Z, hZ⟩ : M.Covector) ⋖ T := covBy_iff_corank.mpr ⟨hZT, hr⟩
  have key : ∀ f, Z f = 0 → T.1 f ≠ 0 → f ∈ sep T.1 B := fun f hf hT => by
    have h2 := (hz hf).resolve_left hT
    have h3 : C.1 f = 0 := Conforms.zeros_subset hCZ hf
    exact ⟨hT, by rw [h2.2, comp_of_eq_zero h3]⟩
  obtain ⟨f, hf, hT⟩ := exists_eq_zero_of_not_le le_rfl hcov.le hcov.lt.not_ge
  exact ⟨⟨Z, hZ⟩, hcov, hCZ, ⟨f, key f hf hT, hf⟩, key⟩

/-- The facets of `T` on a walk from `T` to `R`: the list `u` consists of the facets of `T` that
vanish at an element that separates `T` and `R`; and the predecessors of a facet `X` in the list are
the facets that vanish at an element that separates `X` and a covector `W` with the same zeros. -/
def IsCrossingList (T : M.Covector) (R : E → SignType) (u : List M.Covector) : Prop :=
  u.Nodup ∧ (∀ Y, Y ∈ u ↔ Y ⋖ T ∧ ∃ e ∈ sep T.1 R, Y.1 e = 0) ∧
    ∀ u' X v, u = u' ++ X :: v → ∃ W ∈ M.covectors, zeros X.1 = zeros W ∧
      ∀ Y, Y ∈ u' ↔ Y ⋖ T ∧ ∃ e ∈ sep X.1 W, Y.1 e = 0

/-- The walk from `T` to `R` can be continued to `G` if `R` lies between `T` and `G`. -/
theorem IsCrossingList.exists_append {T : M.Covector} {R G : E → SignType} {u : List M.Covector}
    (h : IsCrossingList T R u) (hR : R ∈ M.covectors) (hG : G ∈ M.covectors)
    (hTR : zeros T.1 = zeros R) (hTG : zeros T.1 = zeros G) (hsub : sep T.1 R ⊆ sep T.1 G) :
    ∃ v, IsCrossingList T G (u ++ v) := by
  induction hn : (sep R G).ncard using Nat.strong_induction_on generalizing R u with
  | _ n ih =>
    subst hn
    by_cases h0 : (sep R G).Nonempty
    swap
    · have hRG : R = G := by
        refine (conforms_of_zeros_subset (hTG.symm.trans hTR).le
          (not_nonempty_iff_eq_empty.mp h0)).eq_of_zeros_subset (hTR.symm.trans hTG).le
      exact ⟨[], by rwa [List.append_nil, ← hRG]⟩
    obtain ⟨e, he⟩ := h0
    obtain ⟨W, hW, -, hWR, hr, hz⟩ := exists_facet hR hG (hTR.symm.trans hTG).le
      (zero_conforms R) (zero_conforms G) he
    obtain ⟨a, haW, haR⟩ : ∃ a, W a = 0 ∧ R a ≠ 0 := by
      by_contra! h'
      have h1 : W = R := hWR.eq_of_zeros_subset fun a ha => h' a ha
      rw [h1] at hr
      omega
    have hTR0 : ∀ f, T.1 f = 0 ↔ R f = 0 := fun f => Set.ext_iff.mp hTR f
    have hTG0 : ∀ f, T.1 f = 0 ↔ G f = 0 := fun f => Set.ext_iff.mp hTG f
    -- where `W` vanishes and `R` does not, `R` agrees with `T`
    have hWsep : ∀ f, W f = 0 → R f ≠ 0 → T.1 f = R f ∧ G f = -T.1 f := fun f hf hRf => by
      have h1 := (hz hf).resolve_left hRf
      have h2 : f ∉ sep T.1 R := fun h2 => by
        have h3 := (hsub h2).2
        rw [h2.2, neg_inj] at h3
        have h4 := h1.2
        rw [h3] at h4
        exact notMem_sep_self (X := G) ⟨fun h5 => hRf (h3.trans h5), h4⟩
      have h3 : T.1 f = R f := eq_of_notMem_sep h2 (fun h => hRf ((hTR0 f).mp h)) hRf
      exact ⟨h3, by rw [h3, h1.2, neg_neg]⟩
    set R' := W ∘ₛ G with hR'
    have hWT : zeros T.1 ⊆ zeros W := hTR.le.trans hWR.zeros_subset
    have hzR' : zeros T.1 = zeros R' := by
      rw [hR', zeros_comp, ← hTG, inter_eq_right.mpr hWT]
    have hsep : ∀ f, f ∈ sep T.1 R' ↔ f ∈ sep T.1 R ∨ (W f = 0 ∧ T.1 f ≠ 0) := fun f => by
      by_cases hWf : W f = 0
      · have h1 : R' f = G f := comp_of_eq_zero hWf
        by_cases hT : T.1 f = 0
        · simp [SignVector.mem_sep, hT]
        · have h2 := (hWsep f hWf fun h => hT ((hTR0 f).mpr h)).2
          exact iff_of_true ⟨hT, by rw [h1, h2, neg_neg]⟩ (Or.inr ⟨hWf, hT⟩)
      · have h1 : R' f = R f := (comp_of_ne_zero hWf).trans (hWR f hWf)
        simp [SignVector.mem_sep, h1, hWf]
    have hsub' : sep T.1 R' ⊆ sep T.1 G := fun f hf => by
      rcases (hsep f).mp hf with hf | ⟨hf, hT⟩
      · exact hsub hf
      · have h2 := (hWsep f hf fun h => hT ((hTR0 f).mpr h)).2
        exact ⟨hT, by rw [h2, neg_neg]⟩
    have hlt : (sep R' G).ncard < (sep R G).ncard := by
      refine ncard_lt_ncard ((ssubset_iff_of_subset fun f hf => ?_).mpr
        ⟨a, (hz haW).resolve_left haR, fun h' => ?_⟩)
      · by_cases hWf : W f = 0
        · have h1 : R' f = G f := comp_of_eq_zero hWf
          rw [SignVector.mem_sep, h1] at hf
          exact (notMem_sep_self (X := G) hf).elim
        · have h1 : R' f = R f := (comp_of_ne_zero hWf).trans (hWR f hWf)
          rwa [SignVector.mem_sep, h1] at hf
      · have h1 : R' a = G a := comp_of_eq_zero haW
        rw [SignVector.mem_sep, h1] at h'
        exact notMem_sep_self (X := G) h'
    have hR'm : R' ∈ M.covectors := M.comp_mem hW hG
    obtain ⟨hnd, hmem, hpre⟩ := h
    -- the facets of the next step
    by_cases hnew : ∃ X : M.Covector, X ⋖ T ∧ X ∉ u ∧ ∃ f, W f = 0 ∧ T.1 f ≠ 0 ∧ X.1 f = 0
    · obtain ⟨X, hX, hXu, f, hWf, hTf, hXf⟩ := hnew
      have hrT : M.corank T.1 = M.corank W + 1 := (corank_congr hTR).trans hr
      have hzXW : zeros X.1 = zeros W :=
        (zeros_subset_of_corank T.2 X.2 hW (Conforms.zeros_subset hX.le) (corank_eq_of_covBy hX)
          hWT hTf hXf hWf).antisymm
        (zeros_subset_of_corank T.2 hW X.2 hWT hrT (Conforms.zeros_subset hX.le) hTf hWf hXf)
      have hsX : ∀ g, g ∈ sep X.1 W ↔ g ∈ sep T.1 R := fun g => by
        by_cases hg : W g = 0
        · have h1 : X.1 g = 0 := hzXW.ge hg
          refine iff_of_false (fun h' => h'.1 h1) fun h' => ?_
          have h2 := (hWsep g hg fun h => h'.1 ((hTR0 g).mpr h)).1
          have h3 := h'
          rw [SignVector.mem_sep, ← h2] at h3
          exact notMem_sep_self (X := T.1) h3
        · have h1 : X.1 g ≠ 0 := fun h1 => hg (hzXW.le h1)
          rw [SignVector.mem_sep, SignVector.mem_sep, hX.le g h1, hWR g hg]
      have hgood : IsCrossingList T R' (u ++ [X]) := by
        refine ⟨List.nodup_append.mpr ⟨hnd, List.nodup_singleton X, fun Y hY Z hZ hYZ => ?_⟩,
          fun Y => ?_, fun u' Z v hv => ?_⟩
        · rw [List.mem_singleton] at hZ
          exact hXu (hZ ▸ hYZ ▸ hY)
        · rw [List.mem_append, List.mem_singleton, hmem]
          constructor
          · rintro (⟨h1, g, hg, h2⟩ | rfl)
            · exact ⟨h1, g, (hsep g).mpr (Or.inl hg), h2⟩
            · exact ⟨hX, f, (hsep f).mpr (Or.inr ⟨hWf, hTf⟩), hXf⟩
          · rintro ⟨h1, g, hg, h2⟩
            rcases (hsep g).mp hg with hg | ⟨hg, hTg⟩
            · exact Or.inl ⟨h1, g, hg, h2⟩
            · exact Or.inr (eq_of_covBy_of_eq_zero h1 hX hTg h2 (hzXW.ge hg))
        · rcases List.eq_nil_or_concat v with rfl | ⟨v, Z', rfl⟩
          · obtain ⟨rfl, h1⟩ := List.append_inj' hv rfl
            obtain rfl : X = Z := by simpa using h1
            exact ⟨W, hW, hzXW, fun Y => by rw [hmem]; simp only [hsX]⟩
          · have h1 : u ++ [X] = (u' ++ Z :: v) ++ [Z'] := by simpa using hv
            exact hpre u' Z v (List.append_inj' h1 rfl).1
      obtain ⟨v, hv⟩ := ih _ hlt hgood hR'm hzR' hsub' rfl
      exact ⟨X :: v, by simpa using hv⟩
    · push Not at hnew
      have hgood : IsCrossingList T R' u := by
        refine ⟨hnd, fun Y => ⟨fun hY => ?_, fun ⟨h1, g, hg, h2⟩ => ?_⟩, hpre⟩
        · obtain ⟨h1, g, hg, h2⟩ := (hmem Y).mp hY
          exact ⟨h1, g, (hsep g).mpr (Or.inl hg), h2⟩
        · by_contra hYu
          rcases (hsep g).mp hg with hg | ⟨hg, hTg⟩
          · exact hYu ((hmem Y).mpr ⟨h1, g, hg, h2⟩)
          · exact hnew Y h1 hYu g hg hTg h2
      exact ih _ hlt hgood hR'm hzR' hsub' rfl

/-- **Shellings of the boundary of a cell of an oriented matroid.** Let `T` and `B` be covectors
with the same zeros. The boundary of the cell `T` has a shelling `m₁ ++ m₂` where `m₁` consists of
the facets of `T` that vanish at an element that separates `T` and `B`. -/
theorem exists_isShelling_Iio (T : M.Covector) {B : E → SignType} (hB : B ∈ M.covectors)
    (h0 : zeros T.1 = zeros B) : ∃ m₁ m₂ : List M.Covector, IsShelling (Iio T) (m₁ ++ m₂) ∧
      ∀ Z, Z ∈ m₁ ↔ Z ⋖ T ∧ ∃ e ∈ sep T.1 B, Z.1 e = 0 := by
  classical
  induction T using WellFoundedLT.induction generalizing B with
  | ind T ih =>
    have hstart : IsCrossingList T T.1 [] :=
      ⟨List.nodup_nil, fun Y => by simp [sep_self], fun u' X v h => by simp at h⟩
    have hsT : ∀ f, f ∈ sep T.1 (-T.1) ↔ T.1 f ≠ 0 := fun f => by
      rw [SignVector.mem_sep, Pi.neg_apply, neg_neg]
      exact and_iff_left rfl
    obtain ⟨m₁, h₁⟩ := hstart.exists_append T.2 hB rfl h0 (by simp [sep_self])
    rw [List.nil_append] at h₁
    obtain ⟨m₂, hnd, hmem, hpre⟩ := h₁.exists_append hB (M.neg_mem T.2) h0 (zeros_neg T.1).symm
      fun f hf => (hsT f).mpr hf.1
    have hall : ∀ Y, Y ∈ m₁ ++ m₂ ↔ Y ⋖ T := fun Y => by
      rw [hmem]
      refine and_iff_left_of_imp fun h => ?_
      obtain ⟨e, h1, h2⟩ := exists_eq_zero_of_not_le le_rfl h.le h.lt.not_ge
      exact ⟨e, (hsT e).mpr h2, h1⟩
    -- the shelling of the boundary of a facet
    have hex : ∀ X, ∃ n : List M.Covector, X ⋖ T → IsShelling (Iio X) n ∧
        ∀ u v, m₁ ++ m₂ = u ++ X :: v → ∃ n₁ n₂, n = n₁ ++ n₂ ∧
          Iio X ∩ {c | ∃ b ∈ u, c ≤ b} = {c | ∃ z ∈ n₁, c ≤ z} := fun X => by
      by_cases hX : X ⋖ T
      swap
      · exact ⟨[], fun h => (hX h).elim⟩
      obtain ⟨u, v, he⟩ := List.append_of_mem ((hall X).mpr hX)
      obtain ⟨W, hW, hXW, hu⟩ := hpre u X v he
      obtain ⟨n₁, n₂, hn, hn₁⟩ := ih X hX.lt hW hXW
      refine ⟨n₁ ++ n₂, fun _ => ⟨hn, fun u' v' he' => ⟨n₁, n₂, rfl, ?_⟩⟩⟩
      obtain rfl : u' = u := by
        have hnd' := List.nodup_append.mp (he' ▸ hnd)
        exact ((List.append_cons_inj_of_notMem (fun h => hnd'.2.2 X h X (by simp) rfl)
          (List.nodup_cons.mp hnd'.2.1).1).mp (he'.symm.trans he)).1
      ext C
      constructor
      · rintro ⟨hC, Y, hY, hCY⟩
        obtain ⟨-, e, he, hYe⟩ := (hu Y).mp hY
        have hCe : C.1 e = 0 := Conforms.zeros_subset hCY hYe
        obtain ⟨Z, hZ, hCZ, hZe, -⟩ := exists_covBy_of_mem_sep (le_of_lt hC) hW hXW (e := e)
          ⟨he.1, by rw [comp_of_eq_zero hCe, he.2]⟩
        exact ⟨Z, (hn₁ Z).mpr ⟨hZ, hZe⟩, hCZ⟩
      · rintro ⟨Z, hZ, hCZ⟩
        obtain ⟨hZX, e, he, hZe⟩ := (hn₁ Z).mp hZ
        refine ⟨hCZ.trans_lt hZX.lt, ?_⟩
        -- the other facet of `T` that contains `Z`
        obtain ⟨Z₁, h₁, Z₂, h₂, hne, hpair⟩ := exists_pair_of_corank Z.2 T.2
          (hZX.le.trans hX.le) (by rw [corank_eq_of_covBy hX, corank_eq_of_covBy hZX])
        obtain ⟨Y, hZY, hYT, hYX⟩ : ∃ Y : M.Covector, Z < Y ∧ Y < T ∧ Y ≠ X := by
          have hZ₁ := (hpair Z₁ h₁).mpr (Or.inl rfl)
          have hZ₂ := (hpair Z₂ h₂).mpr (Or.inr rfl)
          by_cases hX1 : Z₁ = X.1
          · exact ⟨⟨Z₂, h₂⟩, Covector.lt_iff.mpr ⟨hZ₂.1, hZ₂.2.2.1⟩,
              Covector.lt_iff.mpr ⟨hZ₂.2.1, hZ₂.2.2.2⟩,
              fun h => hne (hX1.trans (congrArg Covector.val h).symm)⟩
          · exact ⟨⟨Z₁, h₁⟩, Covector.lt_iff.mpr ⟨hZ₁.1, hZ₁.2.2.1⟩,
              Covector.lt_iff.mpr ⟨hZ₁.2.1, hZ₁.2.2.2⟩,
              fun h => hX1 (congrArg Covector.val h)⟩
        have hYT' : Y ⋖ T := by
          refine covBy_iff_corank.mpr ⟨hYT.le, ?_⟩
          have h1 := corank_lt Y.2 hZY.le (Covector.lt_iff.mp hZY).2
          have h2 := corank_lt T.2 hYT.le (Covector.lt_iff.mp hYT).2
          have h3 := corank_eq_of_covBy hX
          have h4 := corank_eq_of_covBy hZX
          omega
        obtain ⟨f, hYf, hXf⟩ := exists_eq_zero_of_not_le hX.le hYT.le
          fun h => hYX (((hX.eq_or_eq h hYT.le).resolve_right hYT.ne))
        have hZf : Z.1 f = 0 := Conforms.zeros_subset hZY.le hYf
        obtain ⟨Z', hZ', hZZ', -, hall'⟩ := exists_covBy_of_mem_sep hZX.le hW hXW (e := e)
          ⟨he.1, by rw [comp_of_eq_zero hZe, he.2]⟩
        obtain rfl : Z' = Z := (hZX.eq_or_eq hZZ' hZ'.le).resolve_right hZ'.ne
        exact ⟨Y, (hu Y).mpr ⟨hYT', f, hall' f hZf hXf, hYf⟩, hCZ.trans hZY.le⟩
    choose next hnext using hex
    refine ⟨m₁, m₂, .intro next hnd (fun a => (hall a).trans maximal_mem_Iio_iff.symm)
      (fun a ha => (hnext a (maximal_mem_Iio_iff.mp ha)).1)
      fun u a v he => (hnext a ((hall a).mp (by simp [he]))).2 u v he, h₁.2.1⟩

/-! ### Linear extensions of the poset of topes -/

/-- **Tope shellings** (see the book *Oriented Matroids* of Björner, Las Vergnas, Sturmfels, White
and Ziegler). Let `M` be an oriented matroid with a tope `B`, and let `l` be a list of all topes
that is a linear extension of the order `R ≤ T` if `sep B R ⊆ sep B T`: no tope of the list lies
below an earlier one. Then `l` is a shelling of the regular cell complex of the covectors. -/
theorem isShelling_topes {B : E → SignType} (hB : B ∈ M.topes) {l : List M.Covector}
    (hnd : l.Nodup) (hl : ∀ T, T ∈ l ↔ T.1 ∈ M.topes)
    (hord : l.Pairwise fun R T => ¬ sep B T.1 ⊆ sep B R.1) :
    IsShelling (univ : Set M.Covector) l := by
  classical
  have hex : ∀ T : M.Covector, ∃ n₁ n₂ : List M.Covector, T ∈ l → IsShelling (Iio T) (n₁ ++ n₂) ∧
      ∀ Z, Z ∈ n₁ ↔ Z ⋖ T ∧ ∃ e ∈ sep T.1 B, Z.1 e = 0 := fun T => by
    by_cases hT : T ∈ l
    · obtain ⟨n₁, n₂, h⟩ := exists_isShelling_Iio T hB.1
        (zeros_eq_of_mem_topes ((hl T).mp hT) hB)
      exact ⟨n₁, n₂, fun _ => h⟩
    · exact ⟨[], [], fun h => (hT h).elim⟩
  choose n₁ n₂ hn using hex
  have hmax : ∀ T : M.Covector, T ∈ l ↔ Maximal (· ∈ (univ : Set M.Covector)) T := fun T => by
    rw [hl, mem_topes_iff_isMax]
    simp [Maximal, IsMax]
  refine .intro (fun T => n₁ T ++ n₂ T) hnd hmax (fun T hT => (hn T ((hmax T).mpr hT)).1)
    fun u T v he => ⟨n₁ T, n₂ T, rfl, ?_⟩
  have hTl : T ∈ l := by simp [he]
  have hT := (hl T).mp hTl
  have hTB := zeros_eq_of_mem_topes hT hB
  have hn₁ := (hn T hTl).2
  ext C
  constructor
  · rintro ⟨hC, Y, hY, hCY⟩
    -- `T` is not the first tope that contains `C`
    have hne : (sep T.1 (C.1 ∘ₛ B)).Nonempty := by
      by_contra hE
      have h1 : T.1 = C.1 ∘ₛ B := by
        have h2 := zeros_eq_of_mem_topes hT (comp_mem_topes C.2 hB)
        exact (conforms_of_zeros_subset h2.ge (not_nonempty_iff_eq_empty.mp hE)).eq_of_zeros_subset
          h2.le
      rw [he] at hord
      refine (List.pairwise_append.mp hord).2.2 Y hY T List.mem_cons_self fun e hBT => ?_
      have h3 : C.1 e ≠ 0 := fun h3 => by
        have h4 := hBT
        rw [SignVector.mem_sep, h1, comp_of_eq_zero h3] at h4
        exact notMem_sep_self (X := B) h4
      have h5 : T.1 e = Y.1 e := ((le_of_lt hC : C ≤ T) e h3).symm.trans (hCY e h3)
      exact ⟨hBT.1, h5 ▸ hBT.2⟩
    obtain ⟨e, he'⟩ := hne
    obtain ⟨Z, hZ, hCZ, hZe, -⟩ := exists_covBy_of_mem_sep (le_of_lt hC) hB.1 hTB he'
    exact ⟨Z, (hn₁ Z).mpr ⟨hZ, hZe⟩, hCZ⟩
  · rintro ⟨Z, hZ, hCZ⟩
    obtain ⟨hZT, e, he', hZe⟩ := (hn₁ Z).mp hZ
    let Y : M.Covector := ⟨Z.1 ∘ₛ B, M.comp_mem Z.2 hB.1⟩
    have hYT : Y ≠ T := by
      intro h
      have h1 : B e = T.1 e := (comp_of_eq_zero hZe).symm.trans
        (congrFun (congrArg Covector.val h) e)
      have h2 := he'
      rw [SignVector.mem_sep, h1] at h2
      exact notMem_sep_self (X := T.1) h2
    have hsub : sep B Y.1 ⊆ sep B T.1 := fun f hf => by
      by_cases hZf : Z.1 f = 0
      · have h1 : Y.1 f = B f := comp_of_eq_zero hZf
        rw [SignVector.mem_sep, h1] at hf
        exact (notMem_sep_self (X := B) hf).elim
      · have h1 : Y.1 f = T.1 f := (comp_of_ne_zero hZf).trans (hZT.le f hZf)
        rwa [SignVector.mem_sep, h1] at hf
    have hYl : Y ∈ l := (hl Y).mpr (comp_mem_topes Z.2 hB)
    refine ⟨hCZ.trans_lt hZT.lt, Y, ?_, hCZ.trans (conforms_comp Z.1 B)⟩
    rw [he] at hYl hord
    refine (List.mem_append.mp hYl).resolve_right fun h => ?_
    rcases List.mem_cons.mp h with h | h
    · exact hYT h
    · exact (List.pairwise_cons.mp (List.pairwise_append.mp hord).2.1).1 Y h hsub

/-- The poset of topes with a given base has a linear extension; hence **the regular cell complex of
the covectors of an oriented matroid is shellable**. -/
theorem isShellable_covector (M : OrientedMatroid E) :
    IsShellable (univ : Set M.Covector) := by
  obtain ⟨B, hB⟩ := M.topes_nonempty
  obtain ⟨l, h₁, h₂, h₃⟩ := exists_list_of_preorder
    (S := {T : M.Covector | T.1 ∈ M.topes}) (toFinite _) fun T => (sep B T.1).ncard
  refine ⟨l, isShelling_topes hB h₁ h₂ ((h₃.and h₁).imp_of_mem fun {R T} hR hT h hsub => ?_)⟩
  have hs : sep B T.1 = sep B R.1 := eq_of_subset_of_ncard_le hsub (not_lt.mp h.1)
  have hzR := zeros_eq_of_mem_topes hB ((h₂ R).mp hR)
  have hzT := zeros_eq_of_mem_topes hB ((h₂ T).mp hT)
  refine h.2 (Covector.ext (funext fun e => ?_))
  by_cases he : B e = 0
  · exact (hzR.le he : R.1 e = 0).trans (hzT.le he : T.1 e = 0).symm
  · by_cases hR : e ∈ sep B R.1
    · exact neg_injective (hR.2.symm.trans (hs.ge hR).2)
    · exact (eq_of_notMem_sep hR he fun h => he (hzR.ge h)).symm.trans
        (eq_of_notMem_sep (fun h => hR (hs.le h)) he fun h => he (hzT.ge h))

/-- **The dual of the big face lattice of an oriented matroid is CL-shellable.** -/
theorem isCLShellable_dual_faceLattice (M : OrientedMatroid E) :
    IsCLShellable (M.FaceLattice)ᵒᵈ :=
  isShellable_univ_iff.mp (isShellable_covector M)

end TopComb.CellShelling
