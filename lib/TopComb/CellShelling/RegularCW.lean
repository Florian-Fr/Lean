module

public import TopComb.CellShelling.OrderComplexes
public import TopComb.CellPosets.CWPosets

/-!
# Shellings of regular CW complexes

Let `X` be a regular CW complex with face poset `TopComb.CW.FacePoset X`, the set of the closed
cells ordered by inclusion. The definition of a shelling of A. Björner speaks about cells of
positive dimension and about unions of closed cells: a list of the maximal cells is a shelling if
the boundary of every maximal cell of positive dimension has a shelling and the intersection of each
later cell of positive dimension with the union of the earlier ones is the union of the cells in a
nonempty initial part of such a shelling. This is `IsCWShelling`.

## Main definitions and results

* `IsCWShelling K l`: the list `l` of closed cells is a shelling of the set `K` of cells.
* `inter_biUnion_eq_biUnion_iff`: intersections of unions of closed cells of a regular complex are
  given by the face poset.
* `isCWShelling_iff`: **shellings of regular CW complexes are shellings of the face poset** with the
  empty face as a least element.
* `exists_isCWShelling_iff_isCLShellable`: **a finite regular CW complex has a shelling if and only
  if the dual of the face poset, with `⊥` and `⊤` added, is CL-shellable.**
* `IsCWShelling.exists_homotopyEquiv_sphereWedge`: **a finite regular CW complex with a shelling is
  homotopy equivalent to a wedge of spheres.** The cells may have different dimensions.
* `IsCWShelling.isNonpureShellable_orderComplex`: its barycentric subdivision is shellable.

## References

* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984), 7–16.
* A. Björner, M. L. Wachs, *Shellable nonpure complexes and posets. II*, Trans. Amer. Math. Soc. 349
  (1997), 3945–3975.
-/

@[expose] public section

open Set Topology Topology.RelCWComplex TopComb.CW TopComb.CW.FacePoset
open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

universe u

namespace TopComb.CellShelling

variable {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]

/-- **Shellings of regular CW complexes** (A. Björner, 1984). Let `K` be a set of closed cells that
contains with a cell its faces. The list `l` is a shelling of `K` if it lists the maximal cells of
`K`, each of them once, and if the boundaries of the cells `a` of the list of positive dimension
have shellings `next a` such that, for each `a` that is not the first cell, the intersection of `a`
with the union of the earlier cells of the list is the union of the cells in a nonempty initial part
of `next a`. -/
inductive IsCWShelling : Set (FacePoset X) → List (FacePoset X) → Prop
  | intro {K : Set (FacePoset X)} {l : List (FacePoset X)}
      (next : FacePoset X → List (FacePoset X)) (nodup : l.Nodup)
      (mem_iff : ∀ a, a ∈ l ↔ Maximal (· ∈ K) a)
      (boundary : ∀ a, Maximal (· ∈ K) a → 0 < a.dim → IsCWShelling (Iio a) (next a))
      (initial : ∀ u a v, l = u ++ a :: v → u ≠ [] → 0 < a.dim → ∃ m₁ m₂, next a = m₁ ++ m₂ ∧
        m₁ ≠ [] ∧ a.1 ∩ ⋃ b ∈ u, b.1 = ⋃ z ∈ m₁, z.1) : IsCWShelling K l

variable [T2Space X] [IsRegularCW (univ : Set X)]

/-- A cell has a proper face if and only if its dimension is positive. -/
theorem nonempty_Iio_iff {a : FacePoset X} : (Iio a).Nonempty ↔ 0 < a.dim := by
  constructor
  · rintro ⟨b, hb⟩
    exact (Nat.zero_le _).trans_lt (dim_lt_of_lt hb)
  · intro h
    obtain ⟨x, hx⟩ := nonempty_cellFrontier (C := (univ : Set X)) h.ne' a.cell
    refine ⟨carrier x, (mem_iff_carrier_le.mp
      (a.closedCell_cell ▸ cellFrontier_subset_closedCell _ _ hx)).lt_of_ne fun h' => ?_⟩
    have h1 := mem_openCell_carrier x
    rw [h'] at h1
    -- the boundary is covered by open cells of smaller dimension
    obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell a.dim a.cell
    obtain ⟨m, hm, e, -, he⟩ : ∃ m < a.dim, ∃ e, e ∈ I m ∧ x ∈ openCell m e := by
      simpa using hI hx
    have := disjoint_openCell_of_ne (C := (univ : Set X)) (i := e) (j := a.cell)
      fun h => hm.ne (congrArg Sigma.fst h)
    exact disjoint_left.mp this he h1

/-- **Unions and intersections of closed cells.** In a regular CW complex the intersection of a
closed cell `a` with a union of closed cells is the union of other closed cells if and only if the
corresponding statement holds for the sets of the cells contained in them. -/
theorem inter_biUnion_eq_biUnion_iff {a : FacePoset X} {u m : List (FacePoset X)} :
    a.1 ∩ ⋃ b ∈ u, b.1 = ⋃ z ∈ m, z.1 ↔
      Iic a ∩ {c | ∃ b ∈ u, c ≤ b} = {c | ∃ z ∈ m, c ≤ z} := by
  have hcar : ∀ c : FacePoset X, ∃ x, carrier x = c := fun c =>
    ⟨_, carrier_eq_of_mem (map_zero_mem_openCell c.dim c.cell)⟩
  simp only [Set.ext_iff, mem_inter_iff, mem_iUnion, exists_prop, mem_iff_carrier_le, mem_Iic,
    mem_ofPred_eq]
  exact ⟨fun h c => by obtain ⟨x, rfl⟩ := hcar c; exact h x, fun h x => h _⟩

section WithBot

variable {Q : Type*} [PartialOrder Q] {K : Set Q} {a : Q}

/-- The elements of a set of cells and the empty face. -/
def withEmpty (K : Set Q) : Set (WithBot Q) := insert ⊥ (WithBot.some '' K)

omit [PartialOrder Q] in
theorem coe_mem_withEmpty : (a : WithBot Q) ∈ withEmpty K ↔ a ∈ K := by
  simp [withEmpty]

theorem maximal_withEmpty_iff (hK : K.Nonempty) {x : WithBot Q} :
    Maximal (· ∈ withEmpty K) x ↔ ∃ a, Maximal (· ∈ K) a ∧ (a : WithBot Q) = x := by
  constructor
  · rintro ⟨h1, h2⟩
    cases x with
    | bot =>
      obtain ⟨b, hb⟩ := hK
      exact absurd (h2 (coe_mem_withEmpty.mpr hb) bot_le) (WithBot.not_coe_le_bot b)
    | coe a =>
      exact ⟨a, ⟨coe_mem_withEmpty.mp h1, fun b hb h =>
        WithBot.coe_le_coe.mp (h2 (coe_mem_withEmpty.mpr hb) (WithBot.coe_le_coe.mpr h))⟩, rfl⟩
  · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
    refine ⟨coe_mem_withEmpty.mpr h1, fun y hy h => ?_⟩
    cases y with
    | bot => exact bot_le
    | coe b => exact WithBot.coe_le_coe.mpr (h2 (coe_mem_withEmpty.mp hy) (WithBot.coe_le_coe.mp h))

theorem Iio_coe_eq (a : Q) : Iio (a : WithBot Q) = withEmpty (Iio a) := by
  ext x
  cases x with
  | bot => simp [withEmpty]
  | coe b => rw [coe_mem_withEmpty, mem_Iio, mem_Iio, WithBot.coe_lt_coe]

omit [PartialOrder Q] in
theorem withEmpty_univ : withEmpty (univ : Set Q) = univ := by
  ext x
  cases x with
  | bot => simp [withEmpty]
  | coe b => simp [coe_mem_withEmpty]

/-- The boundary of a vertex consists of the empty face. -/
theorem isShelling_singleton_bot : IsShelling ({⊥} : Set (WithBot Q)) [⊥] := by
  have hmax : ∀ x : WithBot Q, Maximal (· ∈ ({⊥} : Set (WithBot Q))) x ↔ x = ⊥ := fun x =>
    ⟨fun h => h.1, fun h => ⟨h, fun y hy _ => (mem_singleton_iff.mp hy).le.trans bot_le⟩⟩
  refine .intro (fun _ => []) (List.nodup_singleton _) (fun x => ?_) (fun x hx => ?_) ?_
  · rw [List.mem_singleton, hmax]
  · rw [(hmax x).mp hx, Iio_bot]
    exact .intro (fun _ => []) List.nodup_nil (fun x => iff_of_false List.not_mem_nil fun h => h.1)
      (fun x h => h.1.elim) (by simp)
  · intro u x v h
    refine ⟨[], [], rfl, ?_⟩
    cases u with
    | nil => simp
    | cons b u => simp at h

/-- The condition on the initial parts, with and without the empty face. -/
theorem Iio_coe_inter_eq_iff {u m : List Q} (hu : u ≠ []) (hm : m ≠ []) (ha : ∀ b ∈ u, ¬ a ≤ b) :
    Iio (a : WithBot Q) ∩ {c | ∃ b ∈ u.map WithBot.some, c ≤ b} =
        {c | ∃ z ∈ m.map WithBot.some, c ≤ z} ↔
      Iic a ∩ {c | ∃ b ∈ u, c ≤ b} = {c | ∃ z ∈ m, c ≤ z} := by
  obtain ⟨b₀, hb₀⟩ := List.exists_mem_of_ne_nil u hu
  obtain ⟨z₀, hz₀⟩ := List.exists_mem_of_ne_nil m hm
  have key : ∀ c : Q, (c : WithBot Q) ∈
      Iio (a : WithBot Q) ∩ {c | ∃ b ∈ u.map WithBot.some, c ≤ b} ↔
      c ∈ Iic a ∩ {c | ∃ b ∈ u, c ≤ b} := fun c => by
    simp only [mem_inter_iff, mem_Iio, WithBot.coe_lt_coe, mem_ofPred_eq, List.mem_map,
      exists_exists_and_eq_and, WithBot.coe_le_coe, mem_Iic]
    refine and_congr_left fun ⟨b, hb, hcb⟩ => ⟨le_of_lt, fun h => h.lt_of_ne ?_⟩
    rintro rfl
    exact ha b hb hcb
  have key' : ∀ c : Q, (c : WithBot Q) ∈ {c : WithBot Q | ∃ z ∈ m.map WithBot.some, c ≤ z} ↔
      c ∈ {c | ∃ z ∈ m, c ≤ z} := fun c => by simp
  constructor
  · intro h
    ext c
    rw [← key, ← key', h]
  · intro h
    ext c
    cases c with
    | bot =>
      exact iff_of_true ⟨WithBot.bot_lt_coe a, b₀, List.mem_map_of_mem hb₀, bot_le⟩
        ⟨z₀, List.mem_map_of_mem hz₀, bot_le⟩
    | coe c => rw [key, key', h]

end WithBot

/-- A shelling of cells gives a shelling of the face poset. -/
theorem IsCWShelling.isShelling {K : Set (FacePoset X)} {l : List (FacePoset X)}
    (h : IsCWShelling K l) (hK : K.Nonempty) : IsShelling (withEmpty K) (l.map WithBot.some) := by
  classical
  induction h with
  | @intro K l next nodup mem_iff _ initial ih =>
    have hmax := fun x => maximal_withEmpty_iff hK (x := x)
    have hinj : Function.Injective (WithBot.some : FacePoset X → WithBot (FacePoset X)) :=
      WithBot.coe_injective
    have hvert : ∀ a : FacePoset X, ¬ 0 < a.dim → Iio (a : WithBot (FacePoset X)) = {⊥} :=
      fun a ha => by
        rw [Iio_coe_eq, not_nonempty_iff_eq_empty.mp fun h => ha (nonempty_Iio_iff.mp h)]
        simp [withEmpty]
    refine .intro (fun x => WithBot.recBotCoe [] (fun a =>
      if 0 < a.dim then (next a).map WithBot.some else [⊥]) x) (nodup.map hinj)
        (fun x => ?_) (fun x hx => ?_) ?_
    · rw [hmax, List.mem_map]
      exact exists_congr fun a => and_congr_left fun _ => mem_iff a
    · obtain ⟨a, ha, rfl⟩ := (hmax x).mp hx
      change IsShelling _ (if 0 < a.dim then (next a).map WithBot.some else [⊥])
      split_ifs with hd
      · rw [Iio_coe_eq]
        exact ih a ha hd (nonempty_Iio_iff.mpr hd)
      · rw [hvert a hd]
        exact isShelling_singleton_bot
    · intro u' x v' h
      obtain ⟨u, w, rfl, rfl, hw⟩ := List.map_eq_append_iff.mp h
      obtain ⟨a, v, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hw
      change ∃ m₁ m₂, (if 0 < a.dim then (next a).map WithBot.some else [⊥]) = m₁ ++ m₂ ∧ _
      by_cases hu : u = []
      · exact ⟨[], _, rfl, by simp [hu]⟩
      have hmaxa := (mem_iff a).mp (by simp)
      have hau : ∀ b ∈ u, ¬ a ≤ b := fun b hb hab => by
        have := hab.antisymm (hmaxa.2 ((mem_iff b).mp (by simp [hb])).1 hab)
        exact (List.nodup_append.mp nodup).2.2 b hb a (by simp) this.symm
      split_ifs with hd
      · obtain ⟨m₁, m₂, h1, h2, h3⟩ := initial u a v rfl hu hd
        exact ⟨m₁.map WithBot.some, m₂.map WithBot.some, by rw [h1, List.map_append],
          (Iio_coe_inter_eq_iff hu h2 hau).mpr (inter_biUnion_eq_biUnion_iff.mp h3)⟩
      · refine ⟨[⊥], [], rfl, ?_⟩
        obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil u hu
        rw [hvert a hd]
        ext c
        simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq, List.mem_singleton,
          exists_eq_left, le_bot_iff, and_iff_left_iff_imp]
        rintro rfl
        exact ⟨b, List.mem_map_of_mem hb, bot_le⟩

/-- A shelling of the face poset is a shelling of cells. -/
theorem isCWShelling_of_isShelling {K' : Set (WithBot (FacePoset X))}
    {l' : List (WithBot (FacePoset X))} (h : IsShelling K' l') : ∀ {K : Set (FacePoset X)}
      {l : List (FacePoset X)}, K.Nonempty → withEmpty K = K' → l.map WithBot.some = l' →
        IsCWShelling K l := by
  induction h with
  | @intro K' l' next' nodup mem_iff hbd initial ih =>
    rintro K l hK rfl rfl
    have hmax := fun x => maximal_withEmpty_iff hK (x := x)
    have hinj : Function.Injective (WithBot.some : FacePoset X → WithBot (FacePoset X)) :=
      WithBot.coe_injective
    have hmem : ∀ a, a ∈ l ↔ Maximal (· ∈ K) a := fun a => by
      rw [← List.mem_map_of_injective hinj, mem_iff, hmax]
      exact ⟨fun ⟨b, hb, h⟩ => hinj h ▸ hb, fun h => ⟨a, h, rfl⟩⟩
    have hnext : ∀ a : FacePoset X, ∃ m : List (FacePoset X), Maximal (· ∈ K) a → 0 < a.dim →
        m.map WithBot.some = next' a := fun a => by
      by_cases h : Maximal (· ∈ K) a ∧ 0 < a.dim
      · have h1 := (hbd a ((hmax _).mpr ⟨a, h.1, rfl⟩)).mem_iff
        have : ∀ x ∈ next' a, x ∈ range (WithBot.some : FacePoset X → WithBot (FacePoset X)) :=
          fun x hx => by
            have h2 := (h1 x).mp hx
            rw [Iio_coe_eq] at h2
            obtain ⟨b, -, hb⟩ := (maximal_withEmpty_iff (nonempty_Iio_iff.mpr h.2)).mp h2
            exact ⟨b, hb⟩
        have h2 : next' a ∈
            range (List.map (WithBot.some : FacePoset X → WithBot (FacePoset X))) := by
          rwa [Set.range_list_map]
        obtain ⟨m, hm⟩ := h2
        exact ⟨m, fun _ _ => hm⟩
      · exact ⟨[], fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
    choose next hnext using hnext
    refine .intro next (nodup.of_map _) hmem (fun a ha hd => ?_) fun u a v h hu hd => ?_
    · exact ih a ((hmax _).mpr ⟨a, ha, rfl⟩) (nonempty_Iio_iff.mpr hd) (Iio_coe_eq a).symm
        (hnext a ha hd)
    · have ha := (hmem a).mp (by simp [h])
      have hau : ∀ b ∈ u, ¬ a ≤ b := fun b hb hab => by
        have h1 := hab.antisymm (ha.2 ((hmem b).mp (by simp [h, hb])).1 hab)
        have h2 : l.Nodup := nodup.of_map _
        rw [h] at h2
        exact (List.nodup_append.mp h2).2.2 b hb a (by simp) h1.symm
      obtain ⟨n₁, n₂, h1, h2⟩ := initial (u.map WithBot.some) a (v.map WithBot.some) (by simp [h])
      rw [← hnext a ha hd] at h1
      obtain ⟨m₁, m₂, h3, rfl, rfl⟩ := List.map_eq_append_iff.mp h1
      have hm : m₁ ≠ [] := by
        rintro rfl
        obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil u hu
        have : (⊥ : WithBot (FacePoset X)) ∈
            Iio (a : WithBot (FacePoset X)) ∩ {c | ∃ b ∈ u.map WithBot.some, c ≤ b} :=
          ⟨WithBot.bot_lt_coe a, b, List.mem_map_of_mem hb, bot_le⟩
        rw [h2] at this
        simp at this
      exact ⟨m₁, m₂, h3, hm,
        inter_biUnion_eq_biUnion_iff.mpr ((Iio_coe_inter_eq_iff hu hm hau).mp h2)⟩

/-- **Shellings of a regular CW complex are shellings of its face poset** with the empty face as a
least element. -/
theorem isCWShelling_iff [Nonempty X] {l : List (FacePoset X)} :
    IsCWShelling univ l ↔
      IsShelling (univ : Set (WithBot (FacePoset X))) (l.map WithBot.some) := by
  have hne : (univ : Set (FacePoset X)).Nonempty :=
    let ⟨x⟩ := ‹Nonempty X›; ⟨carrier x, mem_univ _⟩
  refine ⟨fun h => ?_, fun h => isCWShelling_of_isShelling h hne withEmpty_univ rfl⟩
  rw [← withEmpty_univ]
  exact h.isShelling hne

/-- **Shellable regular CW complexes.** A regular CW complex has a shelling if and only if its face
poset with the empty face as a least element is shellable. -/
theorem exists_isCWShelling_iff [Nonempty X] : (∃ l : List (FacePoset X), IsCWShelling univ l) ↔
    IsShellable (univ : Set (WithBot (FacePoset X))) := by
  constructor
  · rintro ⟨l, h⟩
    exact ⟨_, isCWShelling_iff.mp h⟩
  · rintro ⟨l', h⟩
    have hne : (univ : Set (FacePoset X)).Nonempty :=
      let ⟨x⟩ := ‹Nonempty X›; ⟨carrier x, mem_univ _⟩
    have h1 : ∀ x ∈ l', x ∈ range (WithBot.some : FacePoset X → WithBot (FacePoset X)) :=
      fun x hx => by
        have h2 := (h.mem_iff x).mp hx
        rw [← withEmpty_univ] at h2
        obtain ⟨b, -, hb⟩ := (maximal_withEmpty_iff hne).mp h2
        exact ⟨b, hb⟩
    have h3 : l' ∈ range (List.map (WithBot.some : FacePoset X → WithBot (FacePoset X))) := by
      rwa [Set.range_list_map]
    obtain ⟨l, rfl⟩ := h3
    exact ⟨l, isCWShelling_iff.mpr h⟩

/-- **Shellability and CL-shellability.** A finite regular CW complex has a shelling if and only if
the dual of its face poset, with a least and a greatest element added, is CL-shellable. -/
theorem exists_isCWShelling_iff_isCLShellable [Nonempty X] [RelCWComplex.Finite (univ : Set X)] :
    (∃ l : List (FacePoset X), IsCWShelling univ l) ↔
      LexShelling.IsCLShellable (WithTop (WithBot (FacePoset X)))ᵒᵈ := by
  have : Finite (FacePoset X) := finite_iff.mp inferInstance
  have : Finite (WithBot (FacePoset X)) := inferInstanceAs (Finite (Option (FacePoset X)))
  exact exists_isCWShelling_iff.trans isShellable_univ_iff

/-- **The barycentric subdivision of a shellable regular CW complex is shellable.** -/
theorem IsCWShelling.isNonpureShellable_orderComplex [Nonempty X]
    [RelCWComplex.Finite (univ : Set X)] {l : List (FacePoset X)} (h : IsCWShelling univ l) :
    IsNonpureShellable (orderComplex (FacePoset X)).toPreAbstractSimplicialComplex := by
  have : Finite (FacePoset X) := finite_iff.mp inferInstance
  have : Finite (WithBot (FacePoset X)) := inferInstanceAs (Finite (Option (FacePoset X)))
  exact IsShellable.isNonpureShellable_orderComplex (ι := WithBot.coeOrderHom)
    (fun _ => WithBot.ne_bot_iff_exists.symm) ⟨_, isCWShelling_iff.mp h⟩

/-- **Shellable regular CW complexes are wedges of spheres** (A. Björner; A. Björner and
M. L. Wachs for complexes that are not pure). A nonempty finite regular CW complex with a shelling
is homotopy equivalent to a wedge of finitely many spheres. -/
theorem IsCWShelling.exists_homotopyEquiv_sphereWedge [Nonempty X]
    [RelCWComplex.Finite (univ : Set X)] {l : List (FacePoset X)} (h : IsCWShelling univ l) :
    ∃ (J : Type u) (_ : Finite J) (dim : J → ℕ),
      (∀ j, ∃ c : Finset (FacePoset X), IsMaxChain (· ≤ ·) (c : Set (FacePoset X)) ∧
        c.card = dim j + 1) ∧ Nonempty (X ≃ₕ TopCat.sphereWedge.{u} dim) := by
  have : Finite (FacePoset X) := finite_iff.mp inferInstance
  have : Finite (WithBot (FacePoset X)) := inferInstanceAs (Finite (Option (FacePoset X)))
  have : Nonempty (FacePoset X) := let ⟨x⟩ := ‹Nonempty X›; ⟨carrier x⟩
  obtain ⟨J, hJ, dim, h1, ⟨f⟩⟩ := IsShellable.exists_homotopyEquiv_sphereWedge
    (ι := WithBot.coeOrderHom) (fun _ => WithBot.ne_bot_iff_exists.symm)
      ⟨_, isCWShelling_iff.mp h⟩
  exact ⟨J, hJ, dim, h1, ⟨(realizationHomeomorph X).symm.toHomotopyEquiv.trans f⟩⟩

end TopComb.CellShelling
