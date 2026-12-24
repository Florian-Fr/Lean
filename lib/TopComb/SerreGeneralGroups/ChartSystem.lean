module

public import TopComb.SerreGeneralGroups.FilteredPages

/-!
# Simplicial fibrations with a structure group

Let `π : E → B` be a map of simplicial sets with fibre a pair `Q` of simplicial sets. A chart system
(`TopComb.ChartSystem`) consists of a surjection `r : S → B` of simplicial sets (for a principal
`G`-bundle: the singular simplices of the total space) and of charts, natural in the simplices of
`S`, over the simplices `r e`. Two charts over the same simplex give classes in `H^q(Q)` that differ
by the operation of an element of `G`.

Let `x ∈ F^p` be a cochain of degree `p + q` of the pair over `B` with `d x ∈ F^{p + 1}`. If `G`
acts trivially on `H^q(Q)`, its classes are a function on the `p`-simplices of `B`. For `p = 0` and
`d x ∈ F²` the class is the same invariant class for all vertices, and every invariant class arises
(`TopComb.ChartSystem.exists_mem_filteredCochains_two`): this is the computation of `E₂^{0,q}`.

* `TopComb.ChartSystem.surjective_iff`: the restriction to the fibre is surjective if and only if
  `G` acts trivially on `H*(Q)` and the differentials vanish on the column `0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k] {P Q : SSetPair.{0}} {B : SSet.{0}} {π : P.right ⟶ B}

/-! ### Comparison of charts -/

namespace SimplexChart

/-- The same chart over an equal simplex. -/
def copy {p : ℕ} {σ σ' : B _⦋p⦌} (T : SimplexChart Q π σ) (h : σ = σ') : SimplexChart Q π σ' where
  toHom := T.toHom
  over := h ▸ T.over
  mem := T.mem

theorem IsPullback.copy {p : ℕ} {σ σ' : B _⦋p⦌} {T : SimplexChart Q π σ} (hT : T.IsPullback)
    (h : σ = σ') : (T.copy h).IsPullback where
  mem_iff := hT.mem_iff
  injective := hT.injective
  surjective := h ▸ hT.surjective

theorem valueClass_congr {p q n : ℕ} {σ σ' : B _⦋p⦌} {T : SimplexChart Q π σ}
    {T' : SimplexChart Q π σ'} (h : T.toHom = T'.toHom) (hn : p + q = n)
    (x : filteredCochains k π 1 p n) : T.valueClass hn x = T'.valueClass hn x := by
  rw [valueClass_apply, valueClass_apply]
  refine congrArg _ (Subtype.ext ?_)
  change shuffleValue p q n hn (x.1 ∘ T.toHom.app _) = shuffleValue p q n hn (x.1 ∘ T'.toHom.app _)
  rw [h]

/-- The class for a chart over a vertex is the restriction to the fibre. -/
theorem valueClass_zero {n : ℕ} {σ : B _⦋0⦌} (T : SimplexChart Q π σ)
    (x : filteredCochains k π 1 0 n) {ψ : relCocycles k Q n}
    (h : ∀ f, ψ.1 f = x.1 (T.toHom.app _ (stdSimplex.const 0 0 _, f))) :
    T.valueClass (zero_add n) x = relClass k Q n ψ := by
  rw [valueClass_apply]
  refine congrArg _ (Subtype.ext (funext fun f ↦ ?_))
  exact (shuffleValue_zero_left n _ _ f).trans (h f).symm

/-- The class of the coboundary of an element of `F^p` is zero. -/
theorem valueClass_eq_zero_of_isRelCobd {p q n : ℕ} {σ : B _⦋p⦌} (T : SimplexChart Q π σ)
    (hn : p + q = n) (x : filteredCochains k π 1 p n) (hx : IsRelCobd (stageSub π p) x.1) :
    T.valueClass hn x = 0 := by
  rw [valueClass_eq_zero_iff]
  cases n with
  | zero =>
    rw [show x.1 = 0 from hx]
    change IsRelCobd _ (shuffleValue p q 0 hn 0)
    rw [map_zero]
    exact isRelCobd_zero _
  | succ n =>
    obtain ⟨w, hw, hdw⟩ := hx
    have hw' := T.vanishesOn_pull hw
    rw [← hdw, pull_cobd]
    cases p with
    | zero =>
      obtain rfl : q = n + 1 := by omega
      rw [shuffleValue_cobd_left (zero_add (n + 1))]
      exact ⟨_, hw'.of_box.shuffleValue _, rfl⟩
    | succ p =>
      have h := isRelCobd_shuffleValue_cobd hn (hw'.mono (hornSub_le_boxSub _))
      rwa [hw'.faceRestrict_box, map_zero, sub_zero] at h

theorem valueClass_eq_of_isRelCobd {p q n : ℕ} {σ : B _⦋p⦌} (T : SimplexChart Q π σ)
    (hn : p + q = n) (x x' : filteredCochains k π 1 p n) {y : P.right _⦋n⦌ → k}
    (hy : VanishesOn (stageSub π (p + 1)) y) (hx : IsRelCobd (stageSub π p) (x.1 - x'.1 - y)) :
    T.valueClass hn x = T.valueClass hn x' := by
  let y' : filteredCochains k π 1 p n := ⟨y, mem_filteredCochains_of_vanishesOn hy⟩
  have h := T.valueClass_eq_zero_of_isRelCobd hn (x - x' - y') hx
  rwa [map_sub, map_sub, T.valueClass_eq_zero_of_vanishesOn hn y' hy, sub_zero, sub_eq_zero] at h

end SimplexChart

/-- The operation of a map of pairs on the cohomology of a pair of simplicial sets. -/
abbrev relPullback (k : Type) [CommRing k] {P Q : SSetPair.{0}} (f : P ⟶ Q) (n : ℕ) :
    (relCochains k Q).homology n →ₗ[k] (relCochains k P).homology n :=
  (homologyMap (SSetPair.cochainComplexMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) f) n).hom

variable (k π) in
/-- A **chart system** for a map `π` of simplicial sets, a family `act` of maps of the fibre pair.
-/
structure ChartSystem {G : Type} (act : G → (Q ⟶ Q)) where
  /-- The simplicial set that parametrizes the charts. -/
  total : SSet.{0}
  /-- The simplex of the base of a chart. -/
  proj : total ⟶ B
  surjective : ∀ {p : ℕ} (σ : B _⦋p⦌), ∃ e, proj.app (op ⦋p⦌) e = σ
  /-- The charts. -/
  chart : ∀ {p : ℕ} (e : total _⦋p⦌), SimplexChart Q π (proj.app (op ⦋p⦌) e)
  isPullback : ∀ {p : ℕ} (e : total _⦋p⦌), (chart e).IsPullback
  chart_map : ∀ {m p : ℕ} (f : ⦋m⦌ ⟶ ⦋p⦌) (e : total _⦋p⦌),
    (chart (total.map f.op e)).toHom = SSet.stdSimplex.map f ▷ Q.right ≫ (chart e).toHom
  change : ∀ {p : ℕ} (e e' : total _⦋p⦌), proj.app (op ⦋p⦌) e = proj.app (op ⦋p⦌) e' →
    ∃ g, ∀ {q n : ℕ} (h : p + q = n) (x : filteredCochains k π 1 p n),
      (chart e').valueClass h x = relPullback k (act g) q ((chart e).valueClass h x)
  translate : ∀ (g : G) (e : total _⦋0⦌), ∃ e' : total _⦋0⦌, ∀ (n : ℕ) (f : Q.right _⦋n⦌),
    (chart e').toHom.app (op ⦋n⦌) (stdSimplex.const 0 0 _, f) =
      (chart e).toHom.app (op ⦋n⦌) (stdSimplex.const 0 0 _, (act g).right.app _ f)
  edge : ∀ a b : total _⦋0⦌, ∃ e : total _⦋1⦌, total.δ 0 e = b ∧ total.δ 1 e = a

namespace ChartSystem

variable {G : Type} {act : G → (Q ⟶ Q)} (S : ChartSystem k π act)

/-- A chart over every simplex of the base. -/
def lift {p : ℕ} (σ : B _⦋p⦌) : S.total _⦋p⦌ := (S.surjective σ).choose

theorem proj_lift {p : ℕ} (σ : B _⦋p⦌) : S.proj.app (op ⦋p⦌) (S.lift σ) = σ :=
  (S.surjective σ).choose_spec

/-- The choice of a chart over every simplex of the base. -/
def trivialSystem : TrivialSystem Q π where
  chart σ := (S.chart (S.lift σ)).copy (S.proj_lift σ)
  isPullback σ := (S.isPullback (S.lift σ)).copy (S.proj_lift σ)

theorem trivialSystem_valueClass {p q n : ℕ} (σ : B _⦋p⦌) (hn : p + q = n)
    (x : filteredCochains k π 1 p n) :
    (S.trivialSystem.chart σ).valueClass hn x = (S.chart (S.lift σ)).valueClass hn x :=
  SimplexChart.valueClass_congr rfl hn x

theorem valueClass_face {p q n : ℕ} (e : S.total _⦋p + 1⦌) (j : Fin (p + 2)) (hn : p + q = n)
    (x : filteredCochains k π 1 p n) :
    ((S.chart e).face j).valueClass hn x = (S.chart (S.total.δ j e)).valueClass hn x :=
  SimplexChart.valueClass_congr (S.chart_map _ e).symm hn x

theorem valueClass_cobd {p q n : ℕ} (e : S.total _⦋p + 1⦌) (hn : p + q = n)
    (x : filteredCochains k π 1 p n) :
    (S.chart e).valueClass (by omega : p + 1 + q = n + 1) (SimplexChart.cobdElt x) =
      ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) • (S.chart (S.total.δ j e)).valueClass hn x := by
  rw [SimplexChart.valueClass_cobd _ hn]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [S.valueClass_face]

theorem valueClass_translate {n : ℕ} (g : G) (e : S.total _⦋0⦌) : ∃ e' : S.total _⦋0⦌,
    ∀ x : filteredCochains k π 1 0 n, (S.chart e').valueClass (zero_add n) x =
      relPullback k (act g) n ((S.chart e).valueClass (zero_add n) x) := by
  obtain ⟨e', he'⟩ := S.translate g e
  refine ⟨e', fun x ↦ ?_⟩
  rw [SimplexChart.valueClass_apply (S.chart e)]
  refine Eq.trans ?_ (homologyMap_relClass (act g) _).symm
  refine SimplexChart.valueClass_zero _ x fun f ↦ ?_
  refine (shuffleValue_zero_left n _ _ _).trans ?_
  exact congrArg x.1 (he' n f).symm

/-- The invariant classes of the fibre. -/
def invariants (act : G → (Q ⟶ Q)) (k : Type) [CommRing k] (n : ℕ) :
    Submodule k ((relCochains k Q).homology n) where
  carrier := {u | ∀ g, relPullback k (act g) n u = u}
  add_mem' hu hv g := by rw [map_add, hu g, hv g]
  zero_mem' g := map_zero _
  smul_mem' r u hu g := by rw [map_smul, hu g]

theorem mem_invariants {n : ℕ} {u : (relCochains k Q).homology n} :
    u ∈ invariants act k n ↔ ∀ g, relPullback k (act g) n u = u := Iff.rfl

/-! ### The column `0` -/

/-- The coboundary has the class zero if it lies in `F^{p + 2}`. -/
theorem sum_valueClass_eq_zero {p q n : ℕ} (e : S.total _⦋p + 1⦌) (hn : p + q = n)
    (x : filteredCochains k π 2 p n) : ∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) •
      (S.chart (S.total.δ j e)).valueClass hn (toOne one_le_two x) = 0 := by
  rw [← S.valueClass_cobd]
  exact SimplexChart.valueClass_eq_zero_of_vanishesOn _ _ _ x.2.2

theorem valueClass_eq_of_mem_two {n : ℕ} (e e' : S.total _⦋0⦌) (x : filteredCochains k π 2 0 n) :
    (S.chart e).valueClass (zero_add n) (toOne one_le_two x) =
      (S.chart e').valueClass (zero_add n) (toOne one_le_two x) := by
  obtain ⟨c, h₀, h₁⟩ := S.edge e e'
  have h := S.sum_valueClass_eq_zero c (zero_add n) x
  rw [Fin.sum_univ_two] at h
  change (-1 : ℤ) ^ 0 • (S.chart (S.total.δ 0 c)).valueClass (zero_add n) (toOne one_le_two x) +
    (-1 : ℤ) ^ 1 • (S.chart (S.total.δ 1 c)).valueClass (zero_add n) (toOne one_le_two x) = 0 at h
  rw [h₀, h₁, pow_zero, one_smul, pow_one, neg_smul, one_smul, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h.symm

/-- The class of a cochain with coboundary in `F²` is invariant. -/
theorem valueClass_mem_invariants {n : ℕ} (e : S.total _⦋0⦌) (x : filteredCochains k π 2 0 n) :
    (S.chart e).valueClass (zero_add n) (toOne one_le_two x) ∈ invariants act k n := by
  intro g
  obtain ⟨e', he'⟩ := S.valueClass_translate (n := n) g e
  rw [← he', S.valueClass_eq_of_mem_two e' e]

/-- Classes over all vertices for charts over the vertices, if they are invariant for one chart. -/
theorem valueClass_eq_of_invariant {p q n : ℕ} (hn : p + q = n) {e e' : S.total _⦋p⦌}
    (he : S.proj.app _ e = S.proj.app _ e') (x : filteredCochains k π 1 p n)
    (h : (S.chart e).valueClass hn x ∈ invariants act k q) :
    (S.chart e').valueClass hn x = (S.chart e).valueClass hn x := by
  obtain ⟨g, hg⟩ := S.change e e' he
  rw [hg, h g]

/-- **Every invariant class of the fibre** is the class of a cochain with coboundary in `F²`. -/
theorem exists_mem_filteredCochains_two {n : ℕ} {u : (relCochains k Q).homology n}
    (hu : u ∈ invariants act k n) : ∃ x : filteredCochains k π 2 0 n, ∀ e : S.total _⦋0⦌,
      (S.chart e).valueClass (zero_add n) (toOne one_le_two x) = u := by
  obtain ⟨x, hx⟩ := S.trivialSystem.exists_valueClass_eq (zero_add n) (fun _ ↦ u)
  have hx' (e : S.total _⦋0⦌) : (S.chart e).valueClass (zero_add n) x = u := by
    have h₁ : B.nonDegenerate 0 = Set.univ := by
      rw [SSet.nonDegenerate, SSet.degenerate_zero, Set.compl_empty]
    have h₂ := hx ⟨S.proj.app _ e, h₁ ▸ Set.mem_univ _⟩
    rw [trivialSystem_valueClass] at h₂
    exact (S.valueClass_eq_of_invariant (zero_add n) (S.proj_lift _) x (h₂ ▸ hu)).trans h₂
  obtain ⟨y, hy, hxy⟩ := S.trivialSystem.exists_of_valueClass_eq_zero (p := 1) (q := n)
    (by omega : 0 + 1 + n = n + 1) (SimplexChart.cobdElt x) fun σ ↦ by
      rw [trivialSystem_valueClass, S.valueClass_cobd _ (zero_add n)]
      simp only [hx']
      simp
  obtain ⟨w, hw, hdw⟩ := hxy
  have hw' : w ∈ filteredCochains k π 1 0 n := ⟨hw.mono (stageSub_mono (Nat.zero_le _)), hw.cobd⟩
  have h₂ : x.1 - w ∈ filteredCochains k π 2 0 n := by
    refine ⟨x.2.1.sub hw'.1, ?_⟩
    rw [map_sub, hdw]
    change VanishesOn _ (simplexCobd _ n x.1 - (simplexCobd _ n x.1 - y))
    rwa [sub_sub_cancel]
  refine ⟨⟨_, h₂⟩, fun e ↦ ?_⟩
  · have h : toOne one_le_two ⟨_, h₂⟩ = x - ⟨w, hw'⟩ := rfl
    rw [h, map_sub, hx', SimplexChart.valueClass_eq_zero_of_vanishesOn _ _ _ hw, sub_zero]

/-! ### Restriction to the fibre -/

/-- The map `j` of pairs is the inclusion of the fibre given by the chart `e` over a vertex. -/
def IsFibre (e : S.total _⦋0⦌) (j : Q ⟶ P) : Prop := ∀ (n : ℕ) (f : Q.right _⦋n⦌),
  j.right.app (op ⦋n⦌) f = (S.chart e).toHom.app (op ⦋n⦌) (stdSimplex.const 0 0 _, f)

/-- The class of a cocycle for a chart over a vertex is the restriction of its cohomology class to
the fibre. -/
theorem valueClass_cocycle {n : ℕ} {e : S.total _⦋0⦌} {j : Q ⟶ P} (hj : S.IsFibre e j)
    (z : relCocycles k P n) : (S.chart e).valueClass (zero_add n)
      ⟨z.1, relCocycles_le_filteredCochains 1 n z.2⟩ = relPullback k j n (relClass k P n z) := by
  refine Eq.trans ?_ (homologyMap_relClass j z).symm
  exact SimplexChart.valueClass_zero _ _ fun f ↦ congrArg z.1 (hj n f)

/-- The restrictions of the classes to the fibre are invariant. -/
theorem relPullback_mem_invariants {n : ℕ} {e : S.total _⦋0⦌} {j : Q ⟶ P} (hj : S.IsFibre e j)
    (w : (relCochains k P).homology n) : relPullback k j n w ∈ invariants act k n := by
  obtain ⟨z, rfl⟩ := surjective_relClass w
  rw [← S.valueClass_cocycle hj]
  exact S.valueClass_mem_invariants e ⟨z.1, relCocycles_le_filteredCochains 2 n z.2⟩

/-! ### Totally non-homologous to zero -/

/-- If the differentials vanish on the column `0`, every invariant class of the fibre is the
restriction of a class. -/
theorem exists_of_columnDegenerates (hS : (skeletalTower k π).ColumnDegenerates 0) {n : ℕ}
    {e : S.total _⦋0⦌} {j : Q ⟶ P} (hj : S.IsFibre e j) {u : (relCochains k Q).homology n}
    (hu : u ∈ invariants act k n) : ∃ w, relPullback k j n w = u := by
  obtain ⟨x, hx⟩ := S.exists_mem_filteredCochains_two hu
  have key : ∀ r : ℕ, ∃ y : filteredCochains k π (r + 2) 0 n,
      (S.chart e).valueClass (zero_add n) (toOne (by omega) y) = u := by
    intro r
    induction r with
    | zero => exact ⟨x, hx e⟩
    | succ r ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, hy, hxy⟩ := (columnDegenerates_iff_filteredCochains 0).1 hS (r + 2) n (by omega)
        x.1 x.2
      have hy' : y ∈ filteredCochains k π 1 0 n :=
        ⟨hy.mono (stageSub_mono (Nat.zero_le _)), hy.cobd⟩
      have h₂ : x.1 - y ∈ filteredCochains k π (r + 1 + 2) 0 n := ⟨x.2.1.sub hy'.1, hxy⟩
      refine ⟨⟨_, h₂⟩, ?_⟩
      have h : toOne (by omega) ⟨_, h₂⟩ = toOne (by omega) x - ⟨y, hy'⟩ := rfl
      rw [h, map_sub, hx, SimplexChart.valueClass_eq_zero_of_vanishesOn _ _ _ hy, sub_zero]
  obtain ⟨y, hy⟩ := key n
  have hy' : y.1 ∈ relCocycles k P n :=
    ⟨fun ρ hρ ↦ y.2.1 ρ (mem_stageSub.2 (Or.inr hρ)),
      eq_zero_of_vanishesOn_stageSub (by omega) y.2.2⟩
  exact ⟨relClass k P n ⟨_, hy'⟩, (S.valueClass_cocycle hj ⟨_, hy'⟩).symm.trans hy⟩

/-- If the restriction to the fibre is surjective, the differentials vanish on the column `0`. -/
theorem columnDegenerates_zero_of_surjective {e : S.total _⦋0⦌} {j : Q ⟶ P} (hj : S.IsFibre e j)
    (h : ∀ n, Function.Surjective (relPullback k j n)) :
    (skeletalTower k π).ColumnDegenerates 0 := by
  refine (columnDegenerates_iff_filteredCochains 0).2 fun r n hr x hx ↦ ?_
  let x₂ : filteredCochains k π 2 0 n := ⟨x, filteredCochains_anti hr hx⟩
  obtain ⟨w, hw⟩ := h n ((S.chart e).valueClass (zero_add n) (toOne one_le_two x₂))
  obtain ⟨z, rfl⟩ := surjective_relClass w
  let z₂ : filteredCochains k π 2 0 n := ⟨z.1, relCocycles_le_filteredCochains 2 n z.2⟩
  have hz (e' : S.total _⦋0⦌) :
      (S.chart e').valueClass (zero_add n) (toOne one_le_two (x₂ - z₂)) = 0 := by
    rw [S.valueClass_eq_of_mem_two e' e, map_sub, map_sub, ← hw, sub_eq_zero]
    exact (S.valueClass_cocycle hj z).symm
  obtain ⟨y, hy, hxy⟩ := S.trivialSystem.exists_of_valueClass_eq_zero (zero_add n)
    (toOne one_le_two (x₂ - z₂)) fun σ ↦ by rw [trivialSystem_valueClass, hz]
  refine ⟨y, hy, ?_⟩
  have h₁ : x - y = z.1 + ((toOne one_le_two (x₂ - z₂)).1 - y) := by
    change x - y = z.1 + (x - z.1 - y)
    abel
  have h₂ : simplexCobd _ n (x - y) = 0 := by
    rw [h₁, map_add, z.2.2, zero_add]
    cases n with
    | zero => exact (congrArg _ hxy).trans (map_zero _)
    | succ n =>
      obtain ⟨w, _, hw⟩ := hxy
      rw [← hw, simplexCobd_simplexCobd]
  rw [h₂]
  exact fun _ _ ↦ rfl

/-- **Totally non-homologous to zero and the column `0`.** The restriction to the fibre is
surjective in all degrees if and only if the structure group acts trivially on the cohomology of the
fibre and the differentials vanish on the column `0`. -/
theorem surjective_iff {e : S.total _⦋0⦌} {j : Q ⟶ P} (hj : S.IsFibre e j) :
    (∀ n, Function.Surjective (relPullback k j n)) ↔
      (∀ n (g : G) (u : (relCochains k Q).homology n), relPullback k (act g) n u = u) ∧
        (skeletalTower k π).ColumnDegenerates 0 := by
  refine ⟨fun h ↦ ⟨fun n g u ↦ ?_, S.columnDegenerates_zero_of_surjective hj h⟩,
    fun h n u ↦ S.exists_of_columnDegenerates h.2 hj fun g ↦ h.1 n g u⟩
  obtain ⟨w, rfl⟩ := h n u
  exact S.relPullback_mem_invariants hj w g

/-! ### The second page, column `0` -/

/-- **The column `0` of the second page**: `E₂^{0,n}` is the module of the invariant classes of the
fibre. The isomorphism maps the element given by a cochain `x` with coboundary in `F²` to its class
for any chart over a vertex; for a cocycle this is the restriction to the fibre. -/
theorem exists_secondPageEquiv (e : S.total _⦋0⦌) (n : ℕ) :
    ∃ (φ : filteredCochains k π 2 0 n →ₗ[k]
        ((skeletalTower k π).spectralSequence.page 2).X (0, (n : ℤ)))
      (ε : ((skeletalTower k π).spectralSequence.page 2).X (0, (n : ℤ)) ≃ₗ[k]
        invariants act k n), Function.Surjective φ ∧ ∀ x, (ε (φ x) : (relCochains k Q).homology n) =
          (S.chart e).valueClass (zero_add n) (toOne one_le_two x) := by
  obtain ⟨φ, hφ, hφ₀, -⟩ := exists_filteredPageHom k π 2 one_le_two
  let ψ : filteredCochains k π 2 0 n →ₗ[k] invariants act k n :=
    ((S.chart e).valueClass (zero_add n) ∘ₗ toOne one_le_two).codRestrict _
      (S.valueClass_mem_invariants e)
  have hψ : Function.Surjective ψ := by
    rintro ⟨u, hu⟩
    obtain ⟨x, hx⟩ := S.exists_mem_filteredCochains_two hu
    exact ⟨x, Subtype.ext (hx e)⟩
  obtain ⟨ε, hε⟩ := exists_linearEquiv_of_ker_eq (φ 0 n n (add_zero n)) ψ (hφ _ _ _ _) hψ fun x ↦ by
    rw [hφ₀]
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
  exact ⟨φ 0 n n (add_zero n), ε, hφ _ _ _ _, fun x ↦ congrArg Subtype.val (hε x)⟩

end ChartSystem

end TopComb
