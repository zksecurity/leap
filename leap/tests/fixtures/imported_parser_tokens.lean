module
public import Lean
public meta section
open Lean Parser
partial def skipFn (n : Nat) : ParserFn := fun c s => if n > 0 then skipFn (n - 1) c s else termParser.fn c s
def skipping (p : Parser) : Parser := { p with fn := skipFn 2 }
@[combinator_formatter skipping] def skipping.formatter (p : PrettyPrinter.Formatter) : PrettyPrinter.Formatter := p
@[combinator_parenthesizer skipping] def skipping.parenthesizer (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p
partial def argumentFn (p : ParserFn) (n : Nat) : ParserFn := fun c s => if n > 0 then argumentFn p (n - 1) c s else p c s
def argument (p : Parser) : Parser := { p with fn := argumentFn p.fn 2 }
@[combinator_formatter argument] def argument.formatter (p : PrettyPrinter.Formatter) : PrettyPrinter.Formatter := p
@[combinator_parenthesizer argument] def argument.parenthesizer (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p
@[term_parser] def bow := leading_parser "bow∘" >> argument ("⋈⋈" >> termParser)
namespace Hidden
@[scoped term_parser] def boxed := leading_parser (withAnonymousAntiquot := false) "⊠⊠" >> skipping termParser
end Hidden
end
