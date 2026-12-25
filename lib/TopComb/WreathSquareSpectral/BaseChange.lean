module

public import TopComb.SerreGeneralGroups.LerayHirsch
public import TopComb.SerreSecondPageNatural.FilteredMaps

/-!
# Change of the base and the pages of the simplicial Serre spectral sequence

Let `π : E → B` and `π' : E' → B'` be maps of simplicial sets with subcomplexes `Z ⊆ E`, `Z' ⊆ E'`,
and let `Φ : (E, Z) → (E', Z')` be a map of pairs over a map `β : B → B'`. It induces a morphism
`E_r(E', Z') → E_r(E, Z)` of the spectral sequences of the skeletal filtrations
(`TopComb.baseChangeMap`), which maps the element represented by a cochain `x` to the element
represented by `x ∘ Φ` (`TopComb.baseChangeMap_filteredPageClass`).

* If the differentials that start in a column vanish for `E'`, and if the morphism is surjective on
  this column of the second page, they vanish for `E` (`TopComb.columnDegenerates_of_baseChange`).
* The column `0` of the second page in terms of representatives
  (`TopComb.ChartSystem.exists_columnZeroEquiv`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k] {P P' : SSetPair.{0}} {B B' : SSet.{0}}

/-! ### Maps over a map of the bases -/

theorem skeleton_le_preimage (β : B ⟶ B') (p : ℕ) :
    B.skeleton p ≤ (B'.skeleton p).preimage β := by
  refine iSup_le fun i ↦ iSup_le fun x ↦ (Subcomplex.ofSimplex_le_iff _ _).2 ?_
  exact B'.mem_skeleton _ i.2

theorem stageSub_le_stageSub_comp (π : P.right ⟶ B) (β : B ⟶ B') (p : ℕ) :
    stageSub π p ≤ stageSub (π ≫ β) p := fun _ _ hρ ↦
  mem_stageSub.2 ((mem_stageSub.1 hρ).imp (fun h ↦ skeleton_le_preimage β p _ h) id)

variable {π : P.right ⟶ B} {π' : P'.right ⟶ B'} (Φ : P ⟶ P') (β : B ⟶ B')
  (hΦ : Φ.right ≫ π' = π ≫ β)

include hΦ in
theorem VanishesOn.comp_baseChange {p n : ℕ} {x : P'.right _⦋n⦌ → k}
    (hx : VanishesOn (stageSub π' p) x) :
    VanishesOn (stageSub π p) (x ∘ Φ.right.app (op ⦋n⦌)) :=
  (hx.comp_stageSub Φ hΦ).mono (stageSub_le_stageSub_comp π β p)

/-- The composition of a cochain of the filtration with a map over a map of the bases. -/
def baseChangePull (r p n : ℕ) : filteredCochains k π' r p n →ₗ[k] filteredCochains k π r p n :=
  (LinearMap.funLeft k k (Φ.right.app (op ⦋n⦌))).restrict fun x hx ↦
    ⟨hx.1.comp_baseChange Φ β hΦ, by
      have h := simplexCobd_comp Φ.right x
      change VanishesOn _ (simplexCobd _ n (x ∘ Φ.right.app (op ⦋n⦌)))
      rw [h]
      exact hx.2.comp_baseChange Φ β hΦ⟩

theorem baseChangePull_coe {r p n : ℕ} (x : filteredCochains k π' r p n) :
    (baseChangePull Φ β hΦ r p n x).1 = x.1 ∘ Φ.right.app (op ⦋n⦌) := rfl

include hΦ in
theorem res_baseChange_eq_zero (j : ℤ) (n : ℕ) (x : (relCochains k P').X n)
    (hx : ((skeletalTower k π').res j).f n x = 0) :
    ((skeletalTower k π).res j).f n ((SSetPair.cochainComplexMap Φ).f n x) = 0 := by
  rw [skeletalTower_res_eq_zero_iff, relValues_map]
  exact ((skeletalTower_res_eq_zero_iff j x).1 hx).comp_baseChange Φ β hΦ

variable (k) in
/-- **The morphism of spectral sequences** `E_r(E', Z') → E_r(E, Z)` of a map of pairs
`(E, Z) → (E', Z')` over a map `B → B'` of the bases. -/
def baseChangeMap :
    (skeletalTower k π').spectralSequence ⟶ (skeletalTower k π).spectralSequence :=
  RestrictionTower.spectralSequenceMap (SSetPair.cochainComplexMap Φ)
    (res_baseChange_eq_zero Φ β hΦ)

/-- The morphism of spectral sequences maps the element represented by `x` to the element
represented by the composition of `x` with the map. -/
theorem baseChangeMap_filteredPageClass (r : ℕ) (hr : 1 ≤ r) (p q n : ℕ) (h : p + q = n)
    (x : filteredCochains k π' r p n) :
    ((baseChangeMap k Φ β hΦ).hom r (by exact_mod_cast hr)).f ((p : ℤ), (q : ℤ))
        (filteredPageClass k π' r hr p q n h x) =
      filteredPageClass k π r hr p q n h (baseChangePull Φ β hΦ r p n x) := by
  obtain ⟨x, rfl⟩ := (pageCochainsEquiv k π' r p n).surjective x
  rw [filteredPageClass_eq]
  refine (RestrictionTower.spectralSequenceMap_pageClass _ _ _ _ _ _ _ _ x).trans ?_
  refine (filteredPageClass_eq k π r hr p q n h _).symm.trans (congrArg _ (Subtype.ext ?_))
  exact relValues_map Φ x.1

/-! ### Degeneration -/

/-- If the differentials starting in the column `p` vanish, every element of `E₂^{p,*}` is
represented by a cocycle. -/
theorem exists_cocycle_of_columnDegenerates {p n : ℕ}
    (hT : (skeletalTower k π).ColumnDegenerates p) (x : filteredCochains k π 2 p n) :
    ∃ y, VanishesOn (stageSub π (p + 1)) y ∧ simplexCobd _ n (x.1 - y) = 0 := by
  have key : ∀ r : ℕ, ∃ y, VanishesOn (stageSub π (p + 1)) y ∧
      x.1 - y ∈ filteredCochains k π (r + 2) p n := by
    intro r
    induction r with
    | zero => exact ⟨0, fun _ _ ↦ rfl, by rw [sub_zero]; exact x.2⟩
    | succ r ih =>
      obtain ⟨y, hy, hxy⟩ := ih
      obtain ⟨z, hz, hz'⟩ := (columnDegenerates_iff_filteredCochains p).1 hT (r + 2) n (by omega)
        _ hxy
      refine ⟨y + z, hy.add hz, ?_⟩
      rw [← sub_sub]
      exact ⟨hxy.1.sub (hz.mono (stageSub_mono (Nat.le_succ p))), hz'⟩
  obtain ⟨y, hy, hxy⟩ := key n
  exact ⟨y, hy, eq_zero_of_vanishesOn_stageSub (by omega) hxy.2⟩

include hΦ in
/-- **Degeneration along a morphism.** If the differentials starting in the column `p` vanish in the
spectral sequence of `E'`, and if the morphism `E₂^{p,q}(E') → E₂^{p,q}(E)` is surjective for all
`q`, the differentials starting in the column `p` vanish in the spectral sequence of `E`. -/
theorem columnDegenerates_of_baseChange {p : ℕ} (hT : (skeletalTower k π').ColumnDegenerates p)
    (hs : ∀ q : ℕ, Function.Surjective
      (((baseChangeMap k Φ β hΦ).hom 2 one_le_two).f ((p : ℤ), (q : ℤ)))) :
    (skeletalTower k π).ColumnDegenerates p := by
  refine (columnDegenerates_iff_filteredCochains p).2 fun r n hr x hx ↦ ?_
  rcases lt_or_ge n p with hn | hn
  · have hx₀ := eq_zero_of_vanishesOn_stageSub hn hx.1
    exact ⟨0, fun _ _ ↦ rfl, by rw [hx₀, sub_zero, map_zero]; exact fun _ _ ↦ rfl⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hn
  let x₂ : filteredCochains k π 2 p (p + q) := ⟨x, filteredCochains_anti hr hx⟩
  obtain ⟨v, hv⟩ := hs q (filteredPageClass k π 2 one_le_two p q _ rfl x₂)
  obtain ⟨z, rfl⟩ := surjective_filteredPageClass k π' 2 one_le_two p q _ rfl v
  obtain ⟨y, hy, hzy⟩ := exists_cocycle_of_columnDegenerates hT z
  replace hv := (baseChangeMap_filteredPageClass Φ β hΦ 2 one_le_two p q _ rfl z).symm.trans hv
  rw [eq_comm, ← sub_eq_zero, ← map_sub] at hv
  obtain ⟨w, hw, hxw⟩ := (filteredPageClass_eq_zero_iff k π 2 one_le_two p q _ rfl _).1 hv
  refine ⟨w + y ∘ Φ.right.app _, hw.add (hy.comp_baseChange Φ β hΦ), ?_⟩
  have h₁ : x - (w + y ∘ Φ.right.app _) =
      (x - z.1 ∘ Φ.right.app _ - w) + (z.1 - y) ∘ Φ.right.app _ := by
    change _ = _ + (z.1 ∘ Φ.right.app _ - y ∘ Φ.right.app _)
    abel
  have h₂ : simplexCobd _ (p + q) (x - (w + y ∘ Φ.right.app _)) = 0 := by
    have h₃ : simplexCobd _ (p + q) (x - z.1 ∘ Φ.right.app _ - w) = 0 :=
      hxw.simplexCobd_eq_zero
    rw [h₁, map_add, simplexCobd_comp Φ.right (z.1 - y), hzy, h₃, zero_add]
    rfl
  rw [h₂]
  exact fun _ _ ↦ rfl

/-! ### The column `0` -/

namespace ChartSystem

variable {Q : SSetPair.{0}} {G : Type} {act : G → (Q ⟶ Q)} (S : ChartSystem k π act)

/-- **The column `0` of the second page on representatives**: an isomorphism of `E₂^{0,n}` with the
module of the invariant classes of the fibre that maps the element represented by `x` to the class
of `x` for any chart over a vertex. -/
theorem exists_columnZeroEquiv (e : S.total _⦋0⦌) (n : ℕ) :
    ∃ ε : ((skeletalTower k π).spectralSequence.page 2).X (((0 : ℕ) : ℤ), (n : ℤ)) ≃ₗ[k]
        invariants act k n, ∀ x, (ε (filteredPageClass k π 2 one_le_two 0 n n (zero_add n) x) :
          (relCochains k Q).homology n) =
            (S.chart e).valueClass (zero_add n) (toOne one_le_two x) := by
  let ψ : filteredCochains k π 2 0 n →ₗ[k] invariants act k n :=
    ((S.chart e).valueClass (zero_add n) ∘ₗ toOne one_le_two).codRestrict _
      (S.valueClass_mem_invariants e)
  have hψ : Function.Surjective ψ := by
    rintro ⟨u, hu⟩
    obtain ⟨x, hx⟩ := S.exists_mem_filteredCochains_two hu
    exact ⟨x, Subtype.ext (hx e)⟩
  obtain ⟨ε, hε⟩ := exists_linearEquiv_of_ker_eq
    (filteredPageClass k π 2 one_le_two 0 n n (zero_add n)) ψ
    (surjective_filteredPageClass k π 2 one_le_two 0 n n (zero_add n)) hψ fun x ↦ by
      rw [filteredPageClass_eq_zero_iff]
      constructor
      · rintro ⟨y, hy, hxy⟩
        refine Subtype.ext ?_
        change (S.chart e).valueClass (zero_add n) (toOne one_le_two x) = 0
        rw [← map_zero ((S.chart e).valueClass (zero_add n))]
        refine SimplexChart.valueClass_eq_of_isRelCobd _ _ _ 0 hy ?_
        change IsRelCobd _ (x.1 - 0 - y)
        rwa [sub_zero]
      · intro h
        have h' : (S.chart e).valueClass (zero_add n) (toOne one_le_two x) = 0 :=
          congrArg Subtype.val h
        exact S.trivialSystem.exists_of_valueClass_eq_zero (zero_add n)
          (toOne one_le_two x) fun σ ↦ by
          rw [trivialSystem_valueClass, S.valueClass_eq_of_mem_two _ e, h']
  exact ⟨ε, fun x ↦ congrArg Subtype.val (hε x)⟩

end ChartSystem

end TopComb
