module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic

/-!
# Adding a page to the beginning of a spectral sequence

Let `E` be a spectral sequence that starts with the page `r₀ + 1`, and `K` a complex of the shape of
the page `r₀` with isomorphisms `H(K) ≅ E_{r₀+1}`. Then `K` and the pages of `E` form a spectral
sequence that starts with the page `r₀` (`TopComb.SpectralSequence.prepend`). It is used to add the
page `E₀`, given by the graded pieces of a filtration, to a spectral sequence that starts with `E₁`.

* `TopComb.SpectralSequence.prepend_page_self`, `TopComb.SpectralSequence.prepend_page_of_le`: the
  pages.
* `TopComb.SpectralSequence.prependMap`: morphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace TopComb

namespace SpectralSequence

variable {C : Type*} [Category* C] [Abelian C] {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ r₁ : ℤ}
  (h₁ : r₀ + 1 = r₁)

section

variable (E : SpectralSequence C c r₁) (K : HomologicalComplex C (c r₀))

theorem le_of_le_of_add_one_eq (h₁ : r₀ + 1 = r₁) {r : ℤ} (hr : r₁ ≤ r) : r₀ ≤ r := by lia

theorem le_of_le_of_add_one_eq' {r r' : ℤ} (hrr' : r + 1 = r') {s : ℤ} (hr : s ≤ r) : s ≤ r' := by
  lia

theorem le_of_le_of_ne (h₁ : r₀ + 1 = r₁) {r : ℤ} (hr : r₀ ≤ r) (h : ¬r₀ = r) : r₁ ≤ r := by lia

/-- The pages of `TopComb.SpectralSequence.prepend`. -/
def prependPage (r : ℤ) (hr : r₀ ≤ r) : HomologicalComplex C (c r) :=
  if h : r₀ = r then h ▸ K else E.page r (le_of_le_of_ne h₁ hr h)

theorem prependPage_self : prependPage h₁ E K r₀ le_rfl = K := dite_eq_left rfl

theorem prependPage_of_le (r : ℤ) (hr : r₁ ≤ r) :
    prependPage h₁ E K r (le_of_le_of_add_one_eq h₁ hr) = E.page r hr := dite_eq_right (by lia)

variable (i : ∀ j, K.homology j ≅ (E.page r₁ le_rfl).X j)

/-- The isomorphisms of `TopComb.SpectralSequence.prepend`. -/
@[no_expose] def prependIso (r r' : ℤ) (j : κ) (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    (prependPage h₁ E K r hr).homology j ≅
      (prependPage h₁ E K r' (le_of_le_of_add_one_eq' hrr' hr)).X j :=
  if h : r₀ = r then
    (HomologicalComplex.homologyFunctor C (c r) j).mapIso
        (eqToIso (show prependPage h₁ E K r hr = h ▸ K by
          subst h; exact prependPage_self h₁ E K)) ≪≫
      eqToIso (by subst h; rfl) ≪≫ i j ≪≫ eqToIso (by
        subst h
        obtain rfl : r' = r₁ := by lia
        rw [prependPage_of_le h₁ E K r' le_rfl])
  else
    (HomologicalComplex.homologyFunctor C (c r) j).mapIso
        (eqToIso (prependPage_of_le h₁ E K r (by lia))) ≪≫ E.iso r r' j hrr' (by lia) ≪≫
      (HomologicalComplex.eval C (c r') j).mapIso
        (eqToIso (prependPage_of_le h₁ E K r' (by lia)).symm)

/-- **Adding a page to the beginning of a spectral sequence.** The page `r₀` is the complex `K`,
whose homology is the first page of `E`, and the later pages are those of `E`. -/
def prepend : SpectralSequence C c r₀ where
  page := prependPage h₁ E K
  iso := prependIso h₁ E K i

theorem prepend_page_self : (prepend h₁ E K i).page r₀ le_rfl = K := prependPage_self h₁ E K

theorem prepend_page_of_le (r : ℤ) (hr : r₁ ≤ r) :
    (prepend h₁ E K i).page r (le_of_le_of_add_one_eq h₁ hr) = E.page r hr :=
  prependPage_of_le h₁ E K r hr

/-- The first page of `prepend` is `K`, as an isomorphism. -/
def prependPageSelfIso : (prepend h₁ E K i).page r₀ le_rfl ≅ K :=
  eqToIso (prepend_page_self h₁ E K i)

/-- The later pages of `prepend` are those of `E`, as an isomorphism. -/
def prependPageIso (r : ℤ) (hr : r₁ ≤ r) :
    (prepend h₁ E K i).page r (le_of_le_of_add_one_eq h₁ hr) ≅ E.page r hr :=
  eqToIso (prepend_page_of_le h₁ E K i r hr)

theorem prepend_iso_self (j : κ) :
    ((prepend h₁ E K i).iso r₀ r₁ j h₁ le_rfl).hom ≫ (prependPageIso h₁ E K i r₁ le_rfl).hom.f j =
      HomologicalComplex.homologyMap (prependPageSelfIso h₁ E K i).hom j ≫ (i j).hom := by
  subst h₁
  have key : ∀ (P : HomologicalComplex C (c r₀)) (h : P = K) (Q : HomologicalComplex C (c (r₀ + 1)))
      (h' : Q = E.page (r₀ + 1)) (e : P.homology j ≅ Q.X j),
      e = (HomologicalComplex.homologyFunctor C (c r₀) j).mapIso (eqToIso h) ≪≫
        eqToIso rfl ≪≫ i j ≪≫ eqToIso (by rw [h']) →
      e.hom ≫ (eqToIso h').hom.f j = HomologicalComplex.homologyMap (eqToIso h).hom j ≫
        (i j).hom := by
    rintro _ rfl _ rfl _ rfl
    simp
  exact key _ (prependPage_self rfl E K) _ (prependPage_of_le rfl E K _ le_rfl) _ (dite_eq_left rfl)

theorem prepend_iso_of_le (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₁ ≤ r) (j : κ) :
    ((prepend h₁ E K i).iso r r' j hrr' (le_of_le_of_add_one_eq h₁ hr)).hom ≫
        (prependPageIso h₁ E K i r' (le_of_le_of_add_one_eq' hrr' hr)).hom.f j =
      HomologicalComplex.homologyMap (prependPageIso h₁ E K i r hr).hom j ≫
        (E.iso r r' j hrr' hr).hom := by
  have key : ∀ (P : HomologicalComplex C (c r)) (h : P = E.page r hr)
      (Q : HomologicalComplex C (c r')) (h' : Q = E.page r' (by lia)) (e : P.homology j ≅ Q.X j),
      e = (HomologicalComplex.homologyFunctor C (c r) j).mapIso (eqToIso h) ≪≫
        E.iso r r' j hrr' hr ≪≫ (HomologicalComplex.eval C (c r') j).mapIso (eqToIso h'.symm) →
      e.hom ≫ (eqToIso h').hom.f j = HomologicalComplex.homologyMap (eqToIso h).hom j ≫
        (E.iso r r' j hrr' hr).hom := by
    rintro _ rfl _ rfl _ rfl
    simp
  exact key _ (prependPage_of_le h₁ E K _ hr) _ (prependPage_of_le h₁ E K _ (by lia)) _
    (dite_eq_right (by lia))

end

section Map

variable {E E' : SpectralSequence C c r₁} {K K' : HomologicalComplex C (c r₀)}
  (i : ∀ j, K.homology j ≅ (E.page r₁ le_rfl).X j)
  (i' : ∀ j, K'.homology j ≅ (E'.page r₁ le_rfl).X j)
  (g : K ⟶ K') (f : E ⟶ E')

/-- The maps of pages of `TopComb.SpectralSequence.prependMap`. -/
@[no_expose] def prependPageMap (r : ℤ) (hr : r₀ ≤ r) :
    (prepend h₁ E K i).page r hr ⟶ (prepend h₁ E' K' i').page r hr :=
  if h : r₀ = r then
    eqToHom (show _ = h ▸ K by subst h; exact prepend_page_self h₁ E K i) ≫ (by subst h; exact g) ≫
      eqToHom (show h ▸ K' = _ by subst h; exact (prepend_page_self h₁ E' K' i').symm)
  else (prependPageIso h₁ E K i r (by lia)).hom ≫ f.hom r (by lia) ≫
    (prependPageIso h₁ E' K' i' r (by lia)).inv

theorem prependPageMap_self : prependPageMap h₁ i i' g f r₀ le_rfl =
    (prependPageSelfIso h₁ E K i).hom ≫ g ≫ (prependPageSelfIso h₁ E' K' i').inv :=
  dite_eq_left rfl

theorem prependPageMap_of_le (r : ℤ) (hr : r₁ ≤ r) :
    prependPageMap h₁ i i' g f r (le_of_le_of_add_one_eq h₁ hr) =
    (prependPageIso h₁ E K i r hr).hom ≫ f.hom r hr ≫ (prependPageIso h₁ E' K' i' r hr).inv :=
  dite_eq_right (by lia)

/-- A morphism `f : E ⟶ E'` and a map of complexes `g : K ⟶ K'` that induces the map of the first
pages give a morphism of the spectral sequences with the added pages. -/
def prependMap
    (H : ∀ j, HomologicalComplex.homologyMap g j ≫ (i' j).hom = (i j).hom ≫ (f.hom r₁ le_rfl).f j) :
    prepend h₁ E K i ⟶ prepend h₁ E' K' i' where
  hom r hr := prependPageMap h₁ i i' g f r hr
  comm r r' j hrr' hr := by
    rcases hr.eq_or_lt with h | h
    · subst h
      obtain rfl : r' = r₁ := by lia
      rw [prependPageMap_self, prependPageMap_of_le _ _ _ _ _ r' le_rfl,
        ← cancel_mono ((prependPageIso h₁ E' K' i' r' le_rfl).hom.f j), Category.assoc,
        prepend_iso_self, HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc,
        Category.assoc, Category.assoc, ← HomologicalComplex.comp_f _ _ j, Iso.inv_hom_id,
        HomologicalComplex.id_f, Category.comp_id,
        ← Category.assoc (((prepend _ _ _ _).iso ..).hom),
        prepend_iso_self, Category.assoc, ← H, ← Category.assoc]
      simp only [← HomologicalComplex.homologyMap_comp_assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    · have hr₁ : r₁ ≤ r := by lia
      rw [prependPageMap_of_le _ _ _ _ _ r hr₁, prependPageMap_of_le _ _ _ _ _ r' (by lia),
        ← cancel_mono ((prependPageIso h₁ E' K' i' r' (by lia)).hom.f j), Category.assoc,
        prepend_iso_of_le _ _ _ _ r r' hrr' hr₁, HomologicalComplex.comp_f,
        HomologicalComplex.comp_f, Category.assoc,
        Category.assoc, Category.assoc, ← HomologicalComplex.comp_f _ _ j, Iso.inv_hom_id,
        HomologicalComplex.id_f, Category.comp_id,
        ← Category.assoc (((prepend _ _ _ _).iso ..).hom),
        prepend_iso_of_le _ _ _ _ r r' hrr' hr₁, Category.assoc, ← f.comm r r' j, ← Category.assoc]
      simp only [← HomologicalComplex.homologyMap_comp_assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]

theorem prependMap_hom_self
    (H : ∀ j, HomologicalComplex.homologyMap g j ≫ (i' j).hom = (i j).hom ≫ (f.hom r₁ le_rfl).f j) :
    (prependMap h₁ i i' g f H).hom r₀ le_rfl =
    (prependPageSelfIso h₁ E K i).hom ≫ g ≫ (prependPageSelfIso h₁ E' K' i').inv :=
  prependPageMap_self h₁ i i' g f

theorem prependMap_hom_of_le
    (H : ∀ j, HomologicalComplex.homologyMap g j ≫ (i' j).hom = (i j).hom ≫ (f.hom r₁ le_rfl).f j)
    (r : ℤ) (hr : r₁ ≤ r) : (prependMap h₁ i i' g f H).hom r
      (le_of_le_of_add_one_eq h₁ hr) =
    (prependPageIso h₁ E K i r hr).hom ≫ f.hom r hr ≫ (prependPageIso h₁ E' K' i' r hr).inv :=
  prependPageMap_of_le h₁ i i' g f r hr

theorem prependMap_hom_self_comp
    (H : ∀ j, HomologicalComplex.homologyMap g j ≫ (i' j).hom = (i j).hom ≫ (f.hom r₁ le_rfl).f j) :
    (prependMap h₁ i i' g f H).hom r₀ le_rfl ≫ (prependPageSelfIso h₁ E' K' i').hom =
      (prependPageSelfIso h₁ E K i).hom ≫ g := by
  rw [prependMap_hom_self, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem prependMap_hom_of_le_comp
    (H : ∀ j, HomologicalComplex.homologyMap g j ≫ (i' j).hom = (i j).hom ≫ (f.hom r₁ le_rfl).f j)
    (r : ℤ) (hr : r₁ ≤ r) : (prependMap h₁ i i' g f H).hom r (le_of_le_of_add_one_eq h₁ hr) ≫
      (prependPageIso h₁ E' K' i' r hr).hom = (prependPageIso h₁ E K i r hr).hom ≫ f.hom r hr := by
  rw [prependMap_hom_of_le, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Map

end SpectralSequence

end TopComb
