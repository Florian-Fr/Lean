module

public import TopComb.HomPlus.Orientation
public import TopComb.SpectralSequence.NatClasses

/-!
# The filtration of the cochains of `Hom₊(T, G)` by the support

Let `L` be a complex of joins of simplices with factors indexed by the finite linearly ordered set
`V`, for example `Hom₊(r, s)`. The cochains of `L` are filtered by the number of elements of the
support: `F^p` consists of the cochains that vanish on all cells `η` with `|supp η| ≤ p`, that is,
of the cochains supported on the cells with `|supp η| ≥ p + 1`.

* `JoinComplex.suppFiltration L M p n`: the submodule `F^p C^n`; `JoinComplex.suppSS`: the
  filtration of the extension by zero, whose spectral sequence is `(suppSS R L M).spectralSequence`;
  `JoinComplex.isFiniteBetween_suppSS`: `F^0 = C` and `F^{|V|} = 0`.
* `JoinComplex.onSupport L S`: the complex of the cells whose support lies in `S`, with factors
  indexed by `S`; for `Hom₊(T, G)` this is `Hom₊(T[S], G)`.
* `JoinComplex.entryMap`: the map `F^p C^{q + p} → ∏_S C^q(Hom(T[S], G))`, the product over the sets
  `S` with `p + 1` elements, given by the restriction to the cells with support `S` and by the
  signs of `JoinComplex.rho`. It is surjective, its kernel is `F^{p + 1}`, and it commutes with the
  coboundaries (`surjective_entryMap`, `entryMap_eq_zero_iff`, `cellCoboundary_entryMap`). Also
  `F^p C^n = 0` for `n < p` (`suppFiltration_eq_bot_of_lt`).
* `JoinComplex.grEquiv`: `F^p C^{q + p} / F^{p + 1} C^{q + p} ≅ ∏_S C^q(Hom(T[S], G))`.
* `JoinComplex.zerothPageEquiv` and `JoinComplex.firstPageEquiv`: `E₀^{p,q} ≅ ∏_S C^q(Hom(T[S], G))`
  and `E₁^{p,q} ≅ ∏_S H^q(Hom(T[S], G))`, with their values on the elements represented by a
  cochain.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.2.1,
  pp. 354–355.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory

namespace TopComb.JoinComplex

/-! ### Restriction to a set of factors -/

section OnSupport

variable {V W : Type*} {S : Finset V}

open scoped Classical in
/-- The extension of `η : S → Finset W` by the empty set. -/
def zeroExt (S : Finset V) (η : S → Finset W) : V → Finset W :=
  fun v => if h : v ∈ S then η ⟨v, h⟩ else ∅

theorem zeroExt_of_mem {η : S → Finset W} {v : V} (h : v ∈ S) : zeroExt S η v = η ⟨v, h⟩ :=
  dite_eq_left h

theorem zeroExt_of_notMem {η : S → Finset W} {v : V} (h : v ∉ S) : zeroExt S η v = ∅ :=
  dite_eq_right h

@[simp] theorem zeroExt_coe (η : S → Finset W) (v : S) : zeroExt S η v = η v := zeroExt_of_mem v.2

theorem mem_zeroExt {η : S → Finset W} {v : V} {w : W} :
    w ∈ zeroExt S η v ↔ ∃ h : v ∈ S, w ∈ η ⟨v, h⟩ := by
  by_cases h : v ∈ S
  · rw [zeroExt_of_mem h]
    exact ⟨fun hw => ⟨h, hw⟩, fun ⟨_, hw⟩ => hw⟩
  · rw [zeroExt_of_notMem h]
    exact ⟨fun hw => (notMem_empty _ hw).elim, fun ⟨h', _⟩ => (h h').elim⟩

theorem zeroExt_mono {η θ : S → Finset W} (h : η ≤ θ) : zeroExt S η ≤ zeroExt S θ := by
  intro v w hw
  obtain ⟨hv, hw⟩ := mem_zeroExt.1 hw
  exact mem_zeroExt.2 ⟨hv, h _ hw⟩

theorem zeroExt_injective : Function.Injective (zeroExt S : (S → Finset W) → V → Finset W) :=
  fun η θ h => funext fun v => by rw [← zeroExt_coe η v, h, zeroExt_coe]

/-- The cells of `L` whose support lies in `S`, as a complex of joins with factors indexed by
`S`. -/
def onSupport (L : JoinComplex V W) (S : Finset V) : JoinComplex S W where
  carrier := {η | zeroExt S η ∈ L}
  lower' _ _ h hη := L.lower (zeroExt_mono h) hη

@[simp] theorem mem_onSupport {L : JoinComplex V W} {η : S → Finset W} :
    η ∈ L.onSupport S ↔ zeroExt S η ∈ L := Iff.rfl

/-- The cells of `Hom₊(T, G)` whose support lies in `S` are the cells of `Hom₊(T[S], G)`. -/
theorem onSupport_homPlusCells (r : V → V → Prop) (s : W → W → Prop) (S : Finset V) :
    (homPlusCells r s).onSupport S = homPlusCells (fun a b : S => r a b) s := by
  refine SetLike.ext fun η => ?_
  rw [mem_onSupport, mem_homPlusCells, mem_homPlusCells]
  constructor
  · exact fun h a b hab u hu w hw => h a b hab u (by simpa using hu) w (by simpa using hw)
  · intro h a b hab u hu w hw
    obtain ⟨ha, hu⟩ := mem_zeroExt.1 hu
    obtain ⟨hb, hw⟩ := mem_zeroExt.1 hw
    exact h ⟨a, ha⟩ ⟨b, hb⟩ hab u hu w hw

/-- The cells with support `S` are the cells of `Hom(T[S], G)`. -/
theorem fullCells_onSupport_homPlusCells (r : V → V → Prop) (s : W → W → Prop) (S : Finset V) :
    ((homPlusCells r s).onSupport S).fullCells = homCells (fun a b : S => r a b) s := by
  rw [onSupport_homPlusCells, fullCells_homPlusCells]

variable [Fintype V]

theorem sum_card_zeroExt (η : S → Finset W) (P : V → Prop) [DecidablePred P] :
    ∑ v with P v, #(zeroExt S η v) = ∑ v ∈ ({v | P v} : Finset S), #(η v) := by
  have h : ∀ v ∈ univ, v ∉ S → (if P v then #(zeroExt S η v) else 0) = 0 := fun v _ hv => by
    rw [zeroExt_of_notMem hv, card_empty, ite_self]
  rw [sum_filter, sum_filter, ← sum_subset (subset_univ S) h, ← sum_coe_sort]
  exact sum_congr rfl fun v _ => by rw [zeroExt_coe]

@[simp] theorem size_zeroExt (η : S → Finset W) : size (zeroExt S η) = size η := by
  have h := sum_card_zeroExt η fun _ => True
  rwa [filter_true, filter_true] at h

theorem supp_zeroExt (η : S → Finset W) :
    supp (zeroExt S η) = (supp η).map (Function.Embedding.subtype _) := by
  ext v
  rw [mem_supp, mem_map]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨hv, hw⟩ := mem_zeroExt.1 hw
    exact ⟨⟨v, hv⟩, mem_supp.2 ⟨w, hw⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rw [mem_supp] at hv
    simpa using hv

theorem card_supp_zeroExt (η : S → Finset W) : #(supp (zeroExt S η)) = #(supp η) := by
  rw [supp_zeroExt, card_map]

/-- The support of a function with support `S`. -/
theorem supp_zeroExt_of_full {η : S → Finset W} (h : ∀ v, (η v).Nonempty) :
    supp (zeroExt S η) = S := by
  rw [supp_zeroExt, supp_eq_univ_iff.2 h, univ_eq_attach]
  exact attach_map_val

/-- Every function is the extension of its restriction to its support. -/
theorem zeroExt_restrict {η : V → Finset W} (h : supp η ⊆ S) : zeroExt S (fun v => η v) = η := by
  funext v
  by_cases hv : v ∈ S
  · rw [zeroExt_of_mem hv]
  · rw [zeroExt_of_notMem hv, eq_comm, ← not_nonempty_iff_eq_empty]
    exact fun hne => hv (h (mem_supp.2 hne))

end OnSupport

universe u

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] {R : Type u} [CommRing R]
  {L : JoinComplex V W} {M : ModuleCat.{u} R} {n : ℕ}

section SuppRestrict

variable {S : Finset V}

theorem joinExponent_zeroExt (η : S → Finset W) (v : S) (w : W) :
    joinExponent (zeroExt S η) v w = joinExponent η v w := by
  rw [joinExponent, joinExponent, zeroExt_coe, sum_card_zeroExt]
  simp only [Subtype.coe_lt_coe]

omit [Fintype V] in
theorem eraseAt_zeroExt (η : S → Finset W) (v : S) (w : W) :
    eraseAt (zeroExt S η) v w = zeroExt S (eraseAt η v w) := by
  funext u
  by_cases hu : u ∈ S
  · rw [zeroExt_of_mem hu]
    rcases eq_or_ne (⟨u, hu⟩ : S) v with rfl | h
    · rw [eraseAt_self, eraseAt_self, zeroExt_of_mem hu]
    · rw [eraseAt_of_ne h, eraseAt_of_ne fun h' => h (Subtype.ext h'), zeroExt_of_mem hu]
  · rw [zeroExt_of_notMem hu, eraseAt_of_ne (fun h' : u = v => hu (h'.symm ▸ v.2)),
      zeroExt_of_notMem hu]

/-- A cell of `L.onSupport S` as a cell of `L`. -/
def zeroExtCell (L : JoinComplex V W) (S : Finset V) (n : ℕ) (θ : (L.onSupport S).Cell n) :
    L.Cell n :=
  ⟨zeroExt S θ.1, θ.2.1, (size_zeroExt _).trans θ.2.2⟩

omit [LinearOrder V] [LinearOrder W] in
@[simp] theorem coe_zeroExtCell (θ : (L.onSupport S).Cell n) :
    (zeroExtCell L S n θ).1 = zeroExt S θ.1 := rfl

omit [LinearOrder V] [LinearOrder W] in
theorem valueAt_comp_zeroExtCell (f : L.Cell n → M) (θ : S → Finset W) :
    valueAt (f ∘ zeroExtCell L S n) θ = valueAt f (zeroExt S θ) := by
  by_cases h : θ ∈ L.onSupport S ∧ size θ = n + 1
  · rw [valueAt_of_mem _ h.1 h.2]
    exact (valueAt_of_mem f (θ := zeroExt S θ) h.1 ((size_zeroExt _).trans h.2)).symm
  · rw [valueAt_of_not _ h, valueAt_of_not]
    rwa [size_zeroExt]

theorem coboundary_zeroExtCell (f : L.Cell n → M) :
    coboundary R L M n f ∘ zeroExtCell L S (n + 1) =
      coboundary R (L.onSupport S) M n (f ∘ zeroExtCell L S n) := by
  classical
  funext θ
  rw [Function.comp_apply, coboundary_apply, coboundary_apply, coe_zeroExtCell,
    ← sum_subset (subset_univ S) fun v _ hv => by rw [zeroExt_of_notMem hv, sum_empty],
    ← sum_coe_sort]
  refine sum_congr rfl fun v _ => ?_
  rw [zeroExt_coe]
  refine sum_congr rfl fun w _ => ?_
  rw [valueAt_comp_zeroExtCell, joinSign, joinSign, joinExponent_zeroExt, eraseAt_zeroExt]

variable (R L M S) in
/-- The restriction of cochains to the cells whose support lies in `S`. -/
def suppRestrict : cochainComplex R L M ⟶ cochainComplex R (L.onSupport S) M where
  f n := ModuleCat.ofHom (LinearMap.funLeft R M (zeroExtCell L S n))
  comm' := by
    rintro n _ rfl
    ext1
    refine LinearMap.ext fun f => ?_
    refine (cochainComplex_d_apply _).trans (Eq.trans (coboundary_zeroExtCell f).symm ?_)
    exact (congrArg (fun g : L.Cell (n + 1) → M => g ∘ zeroExtCell L S (n + 1))
      (cochainComplex_d_apply f)).symm

theorem suppRestrict_f_apply (f : L.Cell n → M) (θ : (L.onSupport S).Cell n) :
    ((suppRestrict R L M S).f n f : (L.onSupport S).Cell n → M) θ = f (zeroExtCell L S n θ) := rfl

end SuppRestrict

/-! ### The filtration -/

section Filtration

/-- The functions whose support has at most `p` elements. -/
def suppLE (V W : Type*) [Fintype V] (p : ℤ) : JoinComplex V W where
  carrier := {η | (#(supp η) : ℤ) ≤ p}
  lower' _ _ h hη := (Int.ofNat_le.2 (card_le_card (supp_mono h))).trans hη

omit [LinearOrder V] [LinearOrder W] in
theorem mem_suppLE {p : ℤ} {η : V → Finset W} : η ∈ suppLE V W p ↔ (#(supp η) : ℤ) ≤ p := Iff.rfl

omit [LinearOrder V] [LinearOrder W] in
theorem suppLE_mono {p q : ℤ} (h : p ≤ q) : suppLE V W p ≤ suppLE V W q :=
  fun _ hη => le_trans (mem_suppLE.1 hη) h

omit [LinearOrder V] [LinearOrder W] in
/-- The functions whose support is not `V` are those whose support has at most `|V| - 1`
elements. -/
theorem properSupport_eq_suppLE : properSupport V W = suppLE V W (Fintype.card V - 1) := by
  refine SetLike.ext fun η => ?_
  rw [mem_properSupport, mem_suppLE, Int.le_sub_one_iff, Nat.cast_lt, ← card_univ, Ne,
    ← card_eq_iff_eq_univ, ← card_univ]
  exact ⟨fun h => lt_of_le_of_ne (card_le_univ _) h, ne_of_lt⟩

variable (R L M) in
/-- **The filtration by the support**: `F^p C^n` consists of the cochains that vanish on all cells
whose support has at most `p` elements. -/
def suppFiltration (p : ℤ) (n : ℕ) : Submodule R ((cochainComplex R L M).X n) :=
  relCochains R L M (suppLE V W p) n

theorem mem_suppFiltration {p : ℤ} {f : L.Cell n → M} :
    f ∈ suppFiltration R L M p n ↔ ∀ η : L.Cell n, (#(supp η.1) : ℤ) ≤ p → f η = 0 := Iff.rfl

theorem suppFiltration_anti {p q : ℤ} (h : p ≤ q) (n : ℕ) :
    suppFiltration R L M q n ≤ suppFiltration R L M p n := relCochains_anti (suppLE_mono h) n

theorem d_mem_suppFiltration (p : ℤ) (n m : ℕ) (f : (cochainComplex R L M).X n)
    (hf : f ∈ suppFiltration R L M p n) :
    (cochainComplex R L M).d n m f ∈ suppFiltration R L M p m := d_mem_relCochains n m f hf

theorem suppFiltration_eq_top {p : ℤ} (hp : p ≤ 0) (n : ℕ) : suppFiltration R L M p n = ⊤ := by
  refine eq_top_iff.2 fun f _ => mem_suppFiltration.2 fun η hη => ?_
  have h : #(supp η.1) = 0 := by omega
  rw [card_eq_zero, supp_eq_empty_iff, ← size_eq_zero_iff] at h
  have := size_pos_of_cell η
  omega

theorem suppFiltration_eq_bot {p : ℤ} (hp : Fintype.card V ≤ p) (n : ℕ) :
    suppFiltration R L M p n = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot R).2 (funext fun η => ?_)
  exact mem_suppFiltration.1 hf η ((Int.ofNat_le.2 (card_le_univ _)).trans hp)

/-- `F^p C^n = 0` for `n < p`: the support has at most as many elements as the simplex has
vertices. -/
theorem suppFiltration_eq_bot_of_lt {p : ℤ} (hp : n < p) : suppFiltration R L M p n = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot R).2 (funext fun η => ?_)
  refine mem_suppFiltration.1 hf η ?_
  have h₁ := card_supp_le_size η.1
  rw [η.2.2] at h₁
  omega

variable (R L M) in
/-- The filtration by the support of the extension of the cochain complex by zero. Its spectral
sequence is `(suppSS R L M).spectralSequence`. -/
abbrev suppSS : CochainFiltration ((cochainComplex R L M).extend ComplexShape.embeddingUpNat) :=
  CochainFiltration.ofNat (suppFiltration R L M) suppFiltration_anti d_mem_suppFiltration

/-- The filtration is finite: `F^0 = C` and `F^{|V|} = 0`. -/
theorem isFiniteBetween_suppSS : (suppSS R L M).IsFiniteBetween 0 (Fintype.card V - 1) :=
  CochainFiltration.isFiniteBetween_ofEmbedding _ _ _ (suppFiltration_eq_top le_rfl)
    (suppFiltration_eq_bot (by rw [sub_add_cancel]))

end Filtration

/-! ### The graded pieces -/

section Entry

variable {p q : ℕ}

variable (V p) in
/-- The subsets of `V` with `p + 1` elements. -/
abbrev SuppSets : Type u := {S : Finset V // #S = p + 1}

omit [Fintype V] [LinearOrder V] in
theorem card_suppSets (S : SuppSets V p) : Fintype.card S.1 = p + 1 :=
  (Fintype.card_coe _).trans S.2

theorem comp_zeroExtCell_mem {f : L.Cell n → M} (hf : f ∈ suppFiltration R L M p n)
    (S : SuppSets V p) :
    f ∘ zeroExtCell L S.1 n ∈ relCochains R (L.onSupport S.1) M (properSupport S.1 W) n := by
  intro θ hθ
  refine mem_suppFiltration.1 hf _ ?_
  rw [coe_zeroExtCell, card_supp_zeroExt]
  have h := lt_of_le_of_ne (card_le_univ (supp θ.1)) fun h => hθ (card_eq_iff_eq_univ _ |>.1 h)
  rw [card_suppSets] at h
  omega

variable (R L M p q) in
/-- **The map to the graded piece**: for a cochain `f` of degree `q + p` in `F^p` and a set `S` with
`p + 1` elements, the cochain `η ↦ (-1)^{c(η)} f(η)` on the cells `η` with support `S`, as a cochain
of degree `q` of the complex of products `(L.onSupport S).fullCells`. -/
def entryMap : (L.Cell (q + p) → M) →ₗ[R]
    ∀ S : SuppSets V p, (L.onSupport S.1).fullCells.Cell q → M :=
  LinearMap.pi fun S => rho R (L.onSupport S.1) M q (card_suppSets S) ∘ₗ
    LinearMap.funLeft R M (zeroExtCell L S.1 (q + p))

omit [LinearOrder W] in
theorem entryMap_apply (f : L.Cell (q + p) → M) (S : SuppSets V p)
    (η : (L.onSupport S.1).fullCells.Cell q) :
    entryMap R L M p q f S η = (-1 : ℤ) ^ evenCard (fun v => (η.1 v).1) •
      f (zeroExtCell L S.1 (q + p) (fullCell _ q (card_suppSets S) η)) := rfl

/-- The kernel of the map to the graded piece is `F^{p + 1}`. -/
theorem entryMap_eq_zero_iff {f : L.Cell (q + p) → M}
    (hf : f ∈ suppFiltration R L M p (q + p)) :
    entryMap R L M p q f = 0 ↔ f ∈ suppFiltration R L M (p + 1) (q + p) := by
  constructor
  · refine fun h => mem_suppFiltration.2 fun η hη => ?_
    rcases (show #(supp η.1) ≤ p + 1 by exact_mod_cast hη).lt_or_eq with hlt | heq
    · exact mem_suppFiltration.1 hf η (by omega)
    · let θ : (L.onSupport (supp η.1)).Cell (q + p) := ⟨fun v => η.1 v, by
        rw [mem_onSupport, zeroExt_restrict subset_rfl]
        exact η.2.1, by rw [← size_zeroExt, zeroExt_restrict subset_rfl, η.2.2]⟩
      have hθ : zeroExtCell L _ _ θ = η := Subtype.ext (zeroExt_restrict subset_rfl)
      obtain ⟨θ', h'⟩ := exists_fullCell_eq (card_suppSets ⟨supp η.1, heq⟩) θ
        (not_mem_properSupport_iff.2 fun v => (mem_supp (η := η.1)).1 v.2)
      have := congrFun (congrFun h ⟨supp η.1, heq⟩) θ'
      rw [entryMap_apply] at this
      have h₂ := congrArg (fun m => (-1 : ℤ) ^ evenCard (fun v => (θ'.1 v).1) • m) this
      dsimp only at h₂
      rwa [neg_one_pow_smul_smul, h', hθ, Pi.zero_apply, Pi.zero_apply, smul_zero] at h₂
  · intro h
    funext S η
    rw [entryMap_apply, mem_suppFiltration.1 h, smul_zero, Pi.zero_apply, Pi.zero_apply]
    rw [coe_zeroExtCell, card_supp_zeroExt]
    exact_mod_cast (card_le_univ _).trans (card_suppSets S).le

omit [LinearOrder W] in
/-- Every family of cochains on the cells with support `S`, `|S| = p + 1`, comes from a cochain that
vanishes on all cells whose support does not have `p + 1` elements. -/
theorem exists_entryMap_eq (g : ∀ S : SuppSets V p, (L.onSupport S.1).fullCells.Cell q → M) :
    ∃ f : L.Cell (q + p) → M, (∀ η, #(supp η.1) ≠ p + 1 → f η = 0) ∧
      entryMap R L M p q f = g := by
  classical
  choose g' hg' using fun S : SuppSets V p =>
    (rhoEquiv R (L.onSupport S.1) M q (card_suppSets S)).surjective (g S)
  refine ⟨fun η => if h : #(supp η.1) = p + 1 then valueAt (g' ⟨supp η.1, h⟩).1 (fun v => η.1 v)
    else 0, fun η hη => dite_eq_right hη, ?_⟩
  funext S η
  rw [← hg', rhoEquiv_apply, entryMap_apply, rho_apply]
  congr 1
  have hs : supp (zeroExt S.1 fun v => (η.1 v).1) = S.1 := supp_zeroExt_of_full fun v => (η.1 v).2
  have key : ∀ (T : Finset V) (hT : T = S.1) (hc : #T = p + 1),
      valueAt (g' ⟨T, hc⟩).1 (fun v => zeroExt S.1 (fun v => (η.1 v).1) v) =
        (g' S).1 (fullCell _ q (card_suppSets S) η) := by
    rintro T rfl hc
    simp only [zeroExt_coe]
    exact valueAt_coe (g' S).1 (fullCell _ q (card_suppSets S) η)
  have hc := (congrArg card hs).trans S.2
  exact (dite_eq_left hc).trans (key _ hs hc)

/-- The map to the graded piece is surjective. -/
theorem surjective_entryMap (g : ∀ S : SuppSets V p, (L.onSupport S.1).fullCells.Cell q → M) :
    ∃ f ∈ suppFiltration R L M p (q + p), entryMap R L M p q f = g := by
  obtain ⟨f, hf, h⟩ := exists_entryMap_eq (R := R) (L := L) g
  exact ⟨f, mem_suppFiltration.2 fun η hη => hf η (by omega), h⟩

/-- **The map to the graded piece commutes with the coboundaries.** The cochain `f'` is the
coboundary of `f`, as a cochain of degree `q + 1 + p`. -/
theorem cellCoboundary_entryMap {f : L.Cell (q + p) → M}
    (hf : f ∈ suppFiltration R L M p (q + p)) (S : SuppSets V p) :
    ProductComplex.cellCoboundary R (L.onSupport S.1).fullCells M q (entryMap R L M p q f S) =
      entryMap R L M p (q + 1) ((cochainComplex R L M).d (q + p) (q + 1 + p) f) S := by
  have hd := d_mem_suppFiltration p (q + p) (q + 1 + p) f hf
  refine d_rhoEquiv (V := S.1) (L := L.onSupport S.1) (card_suppSets S)
    ⟨_, comp_zeroExtCell_mem hf S⟩ ⟨_, comp_zeroExtCell_mem hd S⟩ (Subtype.ext ?_)
  exact ConcreteCategory.congr_hom ((suppRestrict R L M S.1).comm (q + p) (q + 1 + p)) f

variable (R L M p q) in
/-- The restriction of `entryMap` to `F^p`. -/
def entryMapOn : suppFiltration R L M p (q + p) →ₗ[R]
    ∀ S : SuppSets V p, (L.onSupport S.1).fullCells.Cell q → M :=
  entryMap R L M p q ∘ₗ (suppFiltration R L M p (q + p)).subtype

theorem entryMapOn_apply (f : suppFiltration R L M p (q + p)) :
    entryMapOn R L M p q f = entryMap R L M p q f.1 := rfl

theorem surjective_entryMapOn : Function.Surjective (entryMapOn R L M p q) := fun g => by
  obtain ⟨f, hf, h⟩ := surjective_entryMap (R := R) (L := L) g
  exact ⟨⟨f, hf⟩, h⟩

theorem ker_entryMapOn : LinearMap.ker (entryMapOn R L M p q) =
    (suppFiltration R L M (p + 1) (q + p)).submoduleOf (suppFiltration R L M p (q + p)) :=
  Submodule.ext fun f => entryMap_eq_zero_iff f.2

variable (R L M p q) in
/-- **The graded pieces**: `F^p C^{q + p} / F^{p + 1} C^{q + p}` is the product of the modules
`C^q(Hom(T[S], G))` over the sets `S` with `p + 1` elements. -/
def grEquiv : (suppFiltration R L M p (q + p) ⧸
      (suppFiltration R L M (p + 1) (q + p)).submoduleOf (suppFiltration R L M p (q + p))) ≃ₗ[R]
    ∀ S : SuppSets V p, (L.onSupport S.1).fullCells.Cell q → M :=
  Submodule.quotEquivOfEq _ _ ker_entryMapOn.symm ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ surjective_entryMapOn

theorem grEquiv_mk (f : suppFiltration R L M p (q + p)) :
    grEquiv R L M p q (Submodule.Quotient.mk f) = entryMap R L M p q f.1 := rfl

/-! ### The pages `E₀` and `E₁` -/

section Pages

variable (R L M) in
/-- The cellular cochain complex of `Hom(T[S], G)`, for `L = Hom₊(T, G)`. -/
abbrev suppCochains (S : Finset V) : CochainComplex (ModuleCat.{u} R) ℕ :=
  ProductComplex.cellCochainComplex R (L.onSupport S).fullCells M

variable (R L M p q) in
/-- The map `entryMap` on the cochains `x ∈ F^p` with `d x ∈ F^{p + r}`. -/
def entryMapOnZ (r : ℤ) : CochainFiltration.natZ (suppFiltration R L M) r p (q + p) →ₗ[R]
    ∀ S : SuppSets V p, (L.onSupport S.1).fullCells.Cell q → M where
  toFun x := entryMap R L M p q x.1
  map_add' x y := map_add (entryMap R L M p q) x.1 y.1
  map_smul' a x := map_smul (entryMap R L M p q) a x.1

theorem entryMapOnZ_apply {r : ℤ}
    (x : CochainFiltration.natZ (suppFiltration R L M) r p (q + p)) :
    entryMapOnZ R L M p q r x = entryMap R L M p q x.1 := rfl

variable (R L M q) in
/-- The component of `entryMapOnZ` for the set `S`, as a map to the cochain complex. -/
def entryAt (r : ℤ) (S : SuppSets V p) :
    CochainFiltration.natZ (suppFiltration R L M) r p (q + p) →ₗ[R]
      (suppCochains R L M S.1).X q where
  toFun x := entryMap R L M p q x.1 S
  map_add' x y := congrFun (map_add (entryMap R L M p q) x.1 y.1) S
  map_smul' a x := congrFun (map_smul (entryMap R L M p q) a x.1) S

theorem entryAt_apply {r : ℤ} (S : SuppSets V p)
    (x : CochainFiltration.natZ (suppFiltration R L M) r p (q + p)) :
    entryAt R L M q r S x = entryMap R L M p q x.1 S := rfl

variable (R L M p q) in
theorem exists_zerothPageEquiv (hn : (p : ℤ) + q = (q + p : ℕ)) :
    ∃ e : ((suppSS R L M).spectralSequence.page 0).X ((p : ℤ), (q : ℤ)) ≃ₗ[R]
        ∀ S : SuppSets V p, (L.onSupport S.1).fullCells.Cell q → M,
      ∀ x, e (CochainFiltration.natClass suppFiltration_anti d_mem_suppFiltration le_rfl hn x) =
        entryMap R L M p q x.1 := by
  refine exists_linearEquiv_of_ker_eq _ (entryMapOnZ R L M p q 0)
    (CochainFiltration.surjective_natClass _ _ le_rfl hn) (fun g => ?_) fun x => ?_
  · obtain ⟨f, hf, h⟩ := surjective_entryMap (R := R) (L := L) g
    exact ⟨⟨f, hf, by
      rw [add_zero]
      exact d_mem_suppFiltration _ _ _ f hf⟩, h⟩
  · refine (CochainFiltration.natClass_eq_zero_iff _ _ le_rfl hn x).trans
      (Iff.trans ?_ (entryMap_eq_zero_iff x.2.1).symm)
    constructor
    · rintro ⟨w, hw, h⟩
      rw [sub_zero] at hw
      exact (Submodule.sub_mem_iff_left _ (d_mem_suppFiltration _ _ _ w hw)).1 h
    · refine fun h => ⟨0, zero_mem _, ?_⟩
      rw [map_zero]
      exact (Submodule.sub_mem_iff_left _ (zero_mem _)).2 h

variable (R L M p q) in
/-- **The page `E₀`**: `E₀^{p,q} ≅ ∏_S C^q(Hom(T[S], G))`, the product over the sets `S` with `p +
1` elements. -/
def zerothPageEquiv :
    ((suppSS R L M).spectralSequence.page 0).X ((p : ℤ), (q : ℤ)) ≃ₗ[R]
      ∀ S : SuppSets V p, (L.onSupport S.1).fullCells.Cell q → M :=
  (exists_zerothPageEquiv R L M p q (by push_cast; ring)).choose

/-- The isomorphism of the page `E₀` maps the element represented by a cochain `x ∈ F^p` to the
restrictions of `x` to the cells with support `S`, with the signs of `ρ`. -/
theorem zerothPageEquiv_natClass (hn : (p : ℤ) + q = (q + p : ℕ))
    (x : CochainFiltration.natZ (suppFiltration R L M) 0 p (q + p)) :
    zerothPageEquiv R L M p q
        (CochainFiltration.natClass suppFiltration_anti d_mem_suppFiltration le_rfl hn x) =
      entryMap R L M p q x.1 :=
  (exists_zerothPageEquiv R L M p q (by push_cast; ring)).choose_spec x

/-- For a cochain `x ∈ F^p` with `d x ∈ F^{p+1}` the restrictions to the cells with support `S` are
cocycles. -/
theorem d_entryMap_eq_zero
    (x : CochainFiltration.natZ (suppFiltration R L M) 1 p (q + p)) (S : SuppSets V p) :
    (suppCochains R L M S.1).d q (q + 1)
      (entryMap R L M p q x.1 S) = 0 := by
  refine (ProductComplex.cellCochainComplex_d_apply _).trans
    ((cellCoboundary_entryMap x.2.1 S).trans ?_)
  have hx : (cochainComplex R L M).d (q + p) (q + 1 + p) x.1 ∈
      suppFiltration R L M (p + 1) (q + 1 + p) := by
    have key : ∀ m, q + p + 1 = m → (cochainComplex R L M).d (q + p) m x.1 ∈
        suppFiltration R L M (p + 1) m := by
      rintro _ rfl
      exact x.2.2
    exact key _ (by omega)
  exact congrFun ((entryMap_eq_zero_iff (suppFiltration_anti (by omega) _ hx)).2 hx) S

variable (R L M p q) in
/-- The map that sends a cochain `x ∈ F^p` with `d x ∈ F^{p+1}` to the classes of its restrictions
to the cells with support `S`, with the signs of `ρ`. -/
def entryClass : CochainFiltration.natZ (suppFiltration R L M) 1 p (q + p) →ₗ[R]
    ∀ S : SuppSets V p,
      (suppCochains R L M S.1).homology q :=
  LinearMap.pi fun S =>
    (suppCochains R L M S.1).moduleCatHomologyClass
      (CochainComplex.next _ _)
      (entryAt R L M q 1 S)
      fun x => d_entryMap_eq_zero x S

theorem entryClass_apply_eq_zero_iff
    (x : CochainFiltration.natZ (suppFiltration R L M) 1 p (q + p)) (S : SuppSets V p) :
    entryClass R L M p q x S = 0 ↔ ∃ y,
      (suppCochains R L M S.1).d
        ((ComplexShape.up ℕ).prev q) q y = entryMap R L M p q x.1 S :=
  HomologicalComplex.moduleCatHomologyClass_eq_zero_iff
    (suppCochains R L M S.1) (CochainComplex.next ℕ q)
    (entryAt R L M q 1 S)
    (fun x => d_entryMap_eq_zero x S) rfl x

theorem mem_natZ_one_of_d_entryMap {f : L.Cell (q + p) → M}
    (hf : f ∈ suppFiltration R L M p (q + p))
    (h : ∀ S : SuppSets V p, ProductComplex.cellCoboundary R (L.onSupport S.1).fullCells M q
      (entryMap R L M p q f S) = 0) :
    f ∈ CochainFiltration.natZ (suppFiltration R L M) 1 p (q + p) := by
  refine CochainFiltration.mem_natZ.2 ⟨hf, ?_⟩
  have h' : (cochainComplex R L M).d (q + p) (q + 1 + p) f ∈
      suppFiltration R L M (p + 1) (q + 1 + p) :=
    (entryMap_eq_zero_iff (d_mem_suppFiltration p (q + p) (q + 1 + p) f hf)).1
      (funext fun S => (cellCoboundary_entryMap hf S).symm.trans (h S))
  have key : ∀ m, q + 1 + p = m → (cochainComplex R L M).d (q + p) m f ∈
      suppFiltration R L M (p + 1) m := by
    rintro _ rfl
    exact h'
  exact key _ (by omega)

theorem surjective_entryClass : Function.Surjective (entryClass R L M p q) := by
  intro ξ
  have h : ∀ S : SuppSets V p, ∃ z : LinearMap.ker ((suppCochains R L M S.1).d q (q + 1)).hom,
      (suppCochains R L M S.1).moduleCatHomologyClass
        (CochainComplex.next ℕ q) (Submodule.subtype _) (fun z => z.2) z = ξ S := fun S =>
    HomologicalComplex.moduleCatHomologyClass_surjective _ _ _ _ (fun x hx => ⟨⟨x, hx⟩, rfl⟩) _
  choose z hz using h
  obtain ⟨f, hf, hz'⟩ := surjective_entryMap (R := R) (L := L) fun S => (z S).1
  refine ⟨⟨f, mem_natZ_one_of_d_entryMap hf fun S =>
    (ProductComplex.cellCochainComplex_d_apply _).symm.trans
      (Eq.trans (congrArg _ (congrFun hz' S)) (z S).2)⟩, funext fun S => (Eq.trans ?_ (hz S))⟩
  exact moduleCatHomologyClass_congr _ _ _ _ (congrFun hz' S)

theorem entryClass_eq_zero_iff
    (x : CochainFiltration.natZ (suppFiltration R L M) 1 p (q + p)) :
    entryClass R L M p q x = 0 ↔
      ∃ w ∈ suppFiltration R L M (p - 1 + 1) ((ComplexShape.up ℕ).prev (q + p)),
        x.1 - (cochainComplex R L M).d ((ComplexShape.up ℕ).prev (q + p)) (q + p) w ∈
          suppFiltration R L M (p + 1) (q + p) := by
  rw [funext_iff, sub_add_cancel]
  refine (forall_congr' fun S => entryClass_apply_eq_zero_iff x S).trans ?_
  rcases q with _ | q
  · have h₁ : ∀ (S : SuppSets V p) y,
        (suppCochains R L M S.1).d
          ((ComplexShape.up ℕ).prev 0) 0 y = 0 := fun S y => by
      rw [(suppCochains R L M S.1).shape _ _ (by simp)]
      rfl
    have h₂ : ∀ w ∈ suppFiltration R L M p ((ComplexShape.up ℕ).prev (0 + p)),
        (cochainComplex R L M).d ((ComplexShape.up ℕ).prev (0 + p)) (0 + p) w = 0 := by
      intro w hw
      rcases p with _ | p
      · rw [(cochainComplex R L M).shape _ _ (by simp)]
        rfl
      · have h : (ComplexShape.up ℕ).prev (0 + (p + 1)) = 0 + p := CochainComplex.prev_nat_succ _
        rw [suppFiltration_eq_bot_of_lt (by rw [h]; omega)] at hw
        rw [(Submodule.mem_bot R).1 hw, map_zero]
    constructor
    · intro h
      refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero]
      refine (Submodule.sub_mem_iff_left _ (zero_mem _)).2
        ((entryMap_eq_zero_iff x.2.1).1 (funext fun S => ?_))
      obtain ⟨y, hy⟩ := h S
      exact hy.symm.trans (h₁ S y)
    · rintro ⟨w, hw, h⟩ S
      rw [h₂ w hw] at h
      have h' := (entryMap_eq_zero_iff x.2.1).2
        ((Submodule.sub_mem_iff_left _ (zero_mem _)).1 h)
      exact ⟨0, (map_zero _).trans (congrFun h' S).symm⟩
  · have h₁ : (ComplexShape.up ℕ).prev (q + 1) = q := CochainComplex.prev_nat_succ _
    have h₂ : (ComplexShape.up ℕ).prev (q + 1 + p) = q + p := by
      rw [add_right_comm]
      exact CochainComplex.prev_nat_succ _
    rw [h₁, h₂]
    have key : ∀ w ∈ suppFiltration R L M p (q + p),
        (x.1 - (cochainComplex R L M).d (q + p) (q + 1 + p) w ∈
          suppFiltration R L M (p + 1) (q + 1 + p) ↔ ∀ S : SuppSets V p,
            (suppCochains R L M S.1).d q (q + 1) (entryMap R L M p q w S) =
                entryMap R L M p (q + 1) x.1 S) := by
      intro w hw
      have hd := d_mem_suppFiltration p (q + p) (q + 1 + p) w hw
      refine (entryMap_eq_zero_iff (Submodule.sub_mem _ x.2.1 hd)).symm.trans ?_
      refine Iff.trans (Eq.congr (map_sub (entryMap R L M p (q + 1)) x.1 _) rfl) ?_
      rw [sub_eq_zero, eq_comm, funext_iff]
      refine forall_congr' fun S => Eq.congr ?_ rfl
      exact (cellCoboundary_entryMap hw S).symm.trans
        (ProductComplex.cellCochainComplex_d_apply _).symm
    constructor
    · intro h
      choose y hy using h
      obtain ⟨w, hw, rfl⟩ := surjective_entryMap (R := R) (L := L) y
      exact ⟨w, hw, (key w hw).2 hy⟩
    · rintro ⟨w, hw, h⟩ S
      exact ⟨_, (key w hw).1 h S⟩

variable (R L M p q) in
theorem exists_firstPageEquiv (hn : (p : ℤ) + q = (q + p : ℕ)) :
    ∃ e : ((suppSS R L M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)) ≃ₗ[R]
        ∀ S : SuppSets V p,
          (suppCochains R L M S.1).homology q,
      ∀ x, e (CochainFiltration.natClass suppFiltration_anti d_mem_suppFiltration zero_le_one hn
        x) = entryClass R L M p q x :=
  exists_linearEquiv_of_ker_eq _ _ (CochainFiltration.surjective_natClass _ _ zero_le_one hn)
    surjective_entryClass fun x =>
      (CochainFiltration.natClass_eq_zero_iff _ _ zero_le_one hn x).trans
        (entryClass_eq_zero_iff x).symm

variable (R L M p q) in
/-- **The page `E₁`**: `E₁^{p,q} ≅ ∏_S H^q(Hom(T[S], G))`, the product over the sets `S` with `p +
1` elements. -/
def firstPageEquiv :
    ((suppSS R L M).spectralSequence.page 1).X ((p : ℤ), (q : ℤ)) ≃ₗ[R]
      ∀ S : SuppSets V p,
        (suppCochains R L M S.1).homology q :=
  (exists_firstPageEquiv R L M p q (by push_cast; ring)).choose

/-- The isomorphism of the page `E₁` maps the element represented by a cochain `x ∈ F^p` with
`d x ∈ F^{p+1}` to the classes of the restrictions of `x` to the cells with support `S`, with the
signs of `ρ`. -/
theorem firstPageEquiv_natClass (hn : (p : ℤ) + q = (q + p : ℕ))
    (x : CochainFiltration.natZ (suppFiltration R L M) 1 p (q + p)) :
    firstPageEquiv R L M p q
        (CochainFiltration.natClass suppFiltration_anti d_mem_suppFiltration zero_le_one hn x) =
      entryClass R L M p q x :=
  (exists_firstPageEquiv R L M p q (by push_cast; ring)).choose_spec x

/-- The other entries: `E_r^{p,q} = 0` if `p < 0`, `p ≥ |V|` or `q < 0`. -/
theorem subsingleton_page_suppSS {a b r : ℤ} (hr : 0 ≤ r)
    (h : a < 0 ∨ (Fintype.card V : ℤ) ≤ a ∨ b < 0) :
    Subsingleton (((suppSS R L M).spectralSequence.page r hr).X (a, b)) := by
  rcases h with h | h | h
  · exact isFiniteBetween_suppSS.subsingleton_page r hr (Or.inl h) b
  · exact isFiniteBetween_suppSS.subsingleton_page r hr (Or.inr (by omega)) b
  · by_cases hn : ∃ n : ℕ, a + b = n
    · obtain ⟨n, hn⟩ := hn
      refine subsingleton_of_forall_eq 0 fun ξ => ?_
      obtain ⟨x, rfl⟩ := CochainFiltration.surjective_natClass _ _ hr hn ξ
      have hx : x = 0 := Subtype.ext ((Submodule.mem_bot R).1
        ((suppFiltration_eq_bot_of_lt (by omega)).le x.2.1))
      rw [hx, map_zero]
    · have := subsingleton_extend_X ComplexShape.embeddingUpNat (cochainComplex R L M)
        (n := a + b) fun i hi => hn ⟨i, hi.symm⟩
      refine CochainFiltration.subsingleton_page _ (fun x _ => ?_) r hr b rfl
      rw [Subsingleton.elim x 0]
      exact zero_mem _

end Pages

end Entry

end TopComb.JoinComplex
