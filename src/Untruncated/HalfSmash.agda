{-# OPTIONS --safe --cubical #-}
{-
  The half-smash G ⋉ Y := cofib (g ↦ (g , y₀)), its structure maps,
  and the interchange law  G ⋉ ΣY ≃∙ Σ(G ⋉ Y)  (overview.md §3.4).

  The interchange is proved with the 3×3 lemma applied to the grid

      1   ←   G   →   G
      ↑       ‖       ↑ fst
      1   ←   G   →  G×Y
      ↓       ‖       ↓ fst
      1   ←   G   →   G

  whose row pushouts are (1, G ⋉ Y, 1) — total pushout Σ(G ⋉ Y) — and
  whose column pushouts are (1, G, G × ΣY) — total pushout G ⋉ ΣY.
-}
module Untruncated.HalfSmash where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.Pushout
open import Cubical.HITs.Susp
open import Cubical.HITs.Wedge
open import Cubical.HITs.SmashProduct

private
  variable
    ℓ ℓ' : Level

-- the half-smash
_⋉_ : Pointed ℓ → Pointed ℓ' → Pointed (ℓ-max ℓ ℓ')
G ⋉ Y = cofib {B = typ G × typ Y} (λ g → g , pt Y) , inl tt

module _ {G : Pointed ℓ} {Y : Pointed ℓ'} where

  -- projection onto Y
  ⋉pr : (G ⋉ Y) →∙ Y
  ⋉pr .fst (inl tt) = pt Y
  ⋉pr .fst (inr (g , y)) = y
  ⋉pr .fst (push g i) = pt Y
  ⋉pr .snd = refl

  -- inclusion of Y along the basepoint of G
  ⋉σ₀ : Y →∙ (G ⋉ Y)
  ⋉σ₀ .fst y = inr (pt G , y)
  ⋉σ₀ .snd = sym (push (pt G))

  -- collapse onto the smash product
  ⋉c : (G ⋉ Y) →∙ (G ⋀∙ Y)
  ⋉c .fst (inl tt) = inl tt
  ⋉c .fst (inr gy) = inr gy
  ⋉c .fst (push g i) = push (inl g) i
  ⋉c .snd = refl

  -- pr splits σ₀
  ⋉pr∘σ₀ : ⋉pr ∘∙ ⋉σ₀ ≡ id∙ Y
  ⋉pr∘σ₀ = ΣPathP (refl , sym (rUnit refl))

-- the interchange G ⋉ ΣY ≃ Σ(G ⋉ Y)
module ⋉Interchange (G : Pointed ℓ) (Y : Pointed ℓ') where
  open 3x3-span

  inst : 3x3-span
  inst .A00 = Unit
  inst .A02 = typ G
  inst .A04 = typ G
  inst .A20 = Unit
  inst .A22 = typ G
  inst .A24 = typ G × typ Y
  inst .A40 = Unit
  inst .A42 = typ G
  inst .A44 = typ G
  inst .f10 = λ _ → tt
  inst .f12 = idfun _
  inst .f14 = fst
  inst .f30 = λ _ → tt
  inst .f32 = idfun _
  inst .f34 = fst
  inst .f01 = λ _ → tt
  inst .f21 = λ _ → tt
  inst .f41 = λ _ → tt
  inst .f03 = idfun _
  inst .f23 = λ g → g , pt Y
  inst .f43 = idfun _
  inst .H11 = λ _ → refl
  inst .H13 = λ _ → refl
  inst .H31 = λ _ → refl
  inst .H33 = λ _ → refl

  -- column 2 : G ≃ Pushout(id, id)
  GIso : Iso (typ G) (A□2 inst)
  GIso .Iso.fun = inl
  GIso .Iso.inv (inl x) = x
  GIso .Iso.inv (inr x) = x
  GIso .Iso.inv (push x i) = x
  GIso .Iso.rightInv (inl x) = refl
  GIso .Iso.rightInv (inr x) = push x
  GIso .Iso.rightInv (push x i) j = push x (i ∧ j)
  GIso .Iso.leftInv x = refl

  -- column 0 : Unit ≃ Pushout(1 ← 1 → 1)
  UnitIso : Iso Unit (A□0 inst)
  UnitIso .Iso.fun _ = inl tt
  UnitIso .Iso.inv _ = tt
  UnitIso .Iso.rightInv (inl tt) = refl
  UnitIso .Iso.rightInv (inr tt) = push tt
  UnitIso .Iso.rightInv (push tt i) j = push tt (i ∧ j)
  UnitIso .Iso.leftInv _ = refl

  -- column 4 : G × ΣY ≃ Pushout(fst, fst)
  ProdIso : Iso (typ G × Susp (typ Y)) (A□4 inst)
  ProdIso .Iso.fun (g , north) = inl g
  ProdIso .Iso.fun (g , south) = inr g
  ProdIso .Iso.fun (g , merid y i) = push (g , y) i
  ProdIso .Iso.inv (inl g) = g , north
  ProdIso .Iso.inv (inr g) = g , south
  ProdIso .Iso.inv (push (g , y) i) = g , merid y i
  ProdIso .Iso.rightInv (inl g) = refl
  ProdIso .Iso.rightInv (inr g) = refl
  ProdIso .Iso.rightInv (push (g , y) i) = refl
  ProdIso .Iso.leftInv (g , north) = refl
  ProdIso .Iso.leftInv (g , south) = refl
  ProdIso .Iso.leftInv (g , merid y i) = refl

  -- rows 0 and 4 : Pushout(1 ← G → G) ≃ Unit
  RowIso : Iso (Pushout (λ (_ : typ G) → tt) (idfun (typ G))) Unit
  RowIso .Iso.fun _ = tt
  RowIso .Iso.inv _ = inl tt
  RowIso .Iso.rightInv _ = refl
  RowIso .Iso.leftInv (inl tt) = refl
  RowIso .Iso.leftInv (inr g) = push g
  RowIso .Iso.leftInv (push g i) j = push g (i ∧ j)

  -- the native span of G ⋉ ΣY matches the column-pushout span
  leftIso : Iso (typ (G ⋉ Susp∙ (typ Y))) (A□○ inst)
  leftIso = pushoutIso _ _ (f□1 inst) (f□3 inst)
    (isoToEquiv GIso)
    (isoToEquiv UnitIso)
    (isoToEquiv ProdIso)
    refl
    refl

  -- the row-pushout span is the suspension span of G ⋉ Y
  rightIso : Iso (A○□ inst) (Susp (typ (G ⋉ Y)))
  rightIso = compIso
    (pushoutIso (f1□ inst) (f3□ inst) _ _
      (idEquiv _)
      (isoToEquiv RowIso)
      (isoToEquiv RowIso)
      refl
      refl)
    PushoutSuspIsoSusp

  ⋉SuspIso : Iso (typ (G ⋉ Susp∙ (typ Y))) (Susp (typ (G ⋉ Y)))
  ⋉SuspIso = compIso leftIso (compIso (3x3-Iso inst) rightIso)

-- packaged as a pointed equivalence
⋉Susp≃∙ : (G : Pointed ℓ) (Y : Pointed ℓ')
        → (G ⋉ Susp∙ (typ Y)) ≃∙ Susp∙ (typ (G ⋉ Y))
⋉Susp≃∙ G Y = isoToEquiv (⋉Interchange.⋉SuspIso G Y) , refl
