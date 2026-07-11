{-# OPTIONS --safe --cubical #-}
{-
  Lemma 1 (sectioned map): if a fibration has a section, the loop space
  of the fibre is a pointed retract of the loop space of the total space.

  We state it for a strict fibration  fst : Σ Z P → Z  with a strict
  section  s : ∀ z → P z, pointing the total space at (z₀ , s z₀):

      Ω (P z₀ , s z₀) ⊴ Ω (Σ Z P , (z₀ , s z₀))

  The retraction sends a loop ℓ = (ζ , π) to the fibre loop
  (s ζ)⁻¹ ∙ π (both flattened with fromPathP), and the retract equation
  is three lines of path algebra because the section is strict.

  The pinch map q : ΣX ∨ ΣY →∙ ΣX with section ι₁ satisfies the
  strictness assumptions judgmentally (q ∘ inl ≐ id), so the general
  pointed version of the lemma is never needed.  `totalEquiv∙` converts
  between a map's domain and the total space of its family of fibres.
-}
module Untruncated.SectionFiber where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace

open import Untruncated.Retract

private
  variable
    ℓ ℓ' : Level

-- fromPathP over a constant family is transportRefl followed by the path
fromPathPConst : {X : Type ℓ} {x y : X} (r : x ≡ y)
               → fromPathP {A = λ _ → X} r ≡ transportRefl x ∙ r
fromPathPConst {X = X} {x = x} =
  J (λ y r → fromPathP {A = λ _ → X} r ≡ transportRefl x ∙ r)
    (rUnit (transportRefl x))

module _ (Z : Pointed ℓ) (P : typ Z → Type ℓ') (s : (z : typ Z) → P z) where
  private
    z₀ = pt Z

  Total∙ : Pointed (ℓ-max ℓ ℓ')
  Total∙ = (Σ (typ Z) P) , (z₀ , s z₀)

  Fib∙ : Pointed ℓ'
  Fib∙ = P z₀ , s z₀

  private
    secΩ : Ω Fib∙ →∙ Ω Total∙
    secΩ .fst p i = z₀ , p i
    secΩ .snd = refl

    retΩ : Ω Total∙ →∙ Ω Fib∙
    retΩ .fst ℓ =
        sym (fromPathP (λ i → s (fst (ℓ i))))
      ∙ fromPathP (λ i → snd (ℓ i))
    retΩ .snd = lCancel (transportRefl (s z₀))

  sectionFiberStrict : Ω Fib∙ ⊴ Ω Total∙
  sectionFiberStrict =
    ⊴Homogeneous secΩ retΩ (isHomogeneousPath _ _) check
    where
    check : (p : typ (Ω Fib∙)) → retΩ .fst (secΩ .fst p) ≡ p
    check p =
        cong (sym (transportRefl (s z₀)) ∙_) (fromPathPConst p)
      ∙ assoc _ _ _
      ∙ cong (_∙ p) (lCancel (transportRefl (s z₀)))
      ∙ sym (lUnit p)

-- a pointed map's domain as the total space of its fibres
module _ {E₀ : Type ℓ} {Z : Pointed ℓ'} (q₀ : E₀ → typ Z)
         (e₀ : E₀) (qpt : q₀ e₀ ≡ pt Z) where

  totalIso : Iso E₀ (Σ (typ Z) (fiber q₀))
  totalIso .Iso.fun x = q₀ x , x , refl
  totalIso .Iso.inv (z , x , p) = x
  totalIso .Iso.rightInv (z , x , p) i = p i , x , λ j → p (i ∧ j)
  totalIso .Iso.leftInv x = refl

  totalEquiv∙ : (E₀ , e₀) ≃∙ ((Σ (typ Z) (fiber q₀)) , (pt Z , e₀ , qpt))
  totalEquiv∙ = isoToEquiv totalIso , λ i → qpt i , e₀ , λ j → qpt (i ∧ j)
