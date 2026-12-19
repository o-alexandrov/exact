//! JavaScript helpers selected by the expressions that reach them.
use super::{Checked, Plan, Stdlib};

macro_rules! range_source {
    ($args:literal, $limit:literal, $body:literal) => {
        concat!(
            "const $range=",
            $args,
            "=>{if(!(n>=0&&n%1===0))throw Error('RangeCount');",
            $limit,
            $body,
            "};",
        )
    };
    ($mapped:expr, $limit:literal) => {
        if $mapped {
            range_source!(
                "(n,f=i=>i)",
                $limit,
                "const a=Array(n);for(let i=0;i<n;i++)a[i]=f(i,i);return a"
            )
        } else {
            range_source!("n", $limit, "return Array.from({length:n},(_,i)=>i)")
        }
    };
}

fn range_source(mapped: bool, limited: bool) -> &'static str {
    if limited {
        range_source!(mapped, "if(n>$rangeLimit)throw Error('IterationLimit');")
    } else {
        range_source!(mapped, "")
    }
}

// Ordinary lists start at depth zero. A page joins an existing list one level down.
macro_rules! measure_value {
    () => {
        concat!(
            "function measure(v,depth){if(depth>maxDepth)throw Error('ValueTooDeep');",
            "if(++nodes>maxNodes)throw Error('ValueTooLarge');",
            "if(Array.isArray(v)){for(const part of v)measure(part,depth+1);return}",
            "if(typeof v!=='string')return;if(bytes+v.length>maxBytes)throw Error('ValueTooLarge');",
            "if(/^[\\x00-\\x7f]*$/.test(v))bytes+=v.length;",
            "else for(const c of v){const n=c.codePointAt(0);bytes+=n<128?1:n<2048?2:n<65536?3:4;",
            "if(bytes>maxBytes)throw Error('ValueTooLarge')}}"
        )
    };
}

// Declaration order is also the order of definitions in the published script.
macro_rules! helpers {
    ($($name:ident => $source:expr,)+) => {
        #[derive(Clone, Copy)]
        pub(crate) enum Helper {
            $($name,)+
        }

        impl Helper {
            pub(crate) const ALL: &'static [Self] = &[$(Self::$name,)+];

            pub(crate) fn source(self) -> &'static str {
                match self {
                    $(Self::$name => $source,)+
                }
            }
        }
    };
}

helpers! {
    Equal => "const equal=(a,b)=>a===b||(Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>equal(v,b[i])));",
    Slice => "const $slice=(v,a,b)=>typeof v=='string'?v.slice(a,b).toWellFormed():v.slice(a,b);",
    Number => "const $num=s=>{s=s.trim();if(!/^[+-]?(\\d+\\.?\\d*|\\.\\d+)([eE][+-]?\\d+)?$/.test(s))return null;const n=+s;return isFinite(n)&&(n||!/[1-9]/.test(s.split(/e/i)[0]))?n:null};",
    Parsed => include_str!("number-rows.js"),
    Fixed => "const $fixed=(n,d)=>isFinite(n)?n.toFixed(d):'';",
    Decimal => concat!(
        "const $group=Intl.NumberFormat('en-US').format;",
        "const $decimal=n=>Number.isFinite(n)?$group(n):'';",
    ),
    Range => range_source(false, false),
    RangeLimit => range_source(false, true),
    // Adding a day to a positive remainder can round a fractional offset up to the next minute.
    Time => "const $time=(t,o,s)=>{const w=Math.trunc(t)+o*6e4;if(!(Math.abs(o)<=1080&&w>=-621355968e5&&w<=253402300799999))return'';const m=(w%864e5+(w<0?864e5:0))%864e5/6e4|0,h=m/60|0,d=h%12||12;return(s=='2-digit'&&d<10?'0':'')+d+':'+String(m%60).padStart(2,'0')+(h<12?' AM':' PM')};",
    Sort => "const $sort=(a,k,d)=>{const c=(x,y)=>(x=x!==x?0:x,y=y!==y?0:y,x<y?-1:x>y?1:0);return a.map((_,i)=>i).sort((i,j)=>d?c(k[j],k[i]):c(k[i],k[j])).map(i=>a[i])};",
    EscapeHtml => concat!(
        r#"const $entities={'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'};"#,
        "const $escapeHtml=s=>{if(s.length*6>$htmlLimit){",
        "let bytes=0;for(const c of s){const n=c.codePointAt(0);",
        "bytes+=$entities[c]?.length??(n<128?1:n<2048?2:n<65536?3:4);",
        "if(bytes>$htmlLimit)throw Error('StringTooLong')}}",
        r#"return s.replace(/[&<>"']/g,c=>$entities[c])};"#,
    ),
    StringExtent => concat_limit(),
    CheckedConcat => "const $concat=(a,b,limit)=>{if(!$fits(a,b,limit))throw Error('StringTooLong');return a+b};",
    CheckedText => "const $checkedText=(v,limit)=>{if(!$fits(v,'',limit))throw Error('StringTooLong');return v};",
    CheckedJoin => concat!(
        "function $checkedJoin(items,sep,limit){if(!items.length)return '';",
        "const gaps=items.length-1,size=s=>{let n=0;for(const c of s){const v=c.codePointAt(0);n+=v<128?1:v<2048?2:v<65536?3:4}return n};",
        "let n=gaps*sep.length;for(const s of items)n+=String(s).length;",
        "if(n*3>limit){if(n>limit)throw Error('StringTooLong');n=gaps*size(sep);",
        "for(const s of items){n+=size(String(s));if(n>limit)throw Error('StringTooLong')}}return items.join(sep)};"
    ),
    CheckedList => concat!(
        "function $checkedList(value,maxBytes,maxNodes,maxDepth){let bytes=0,nodes=0;",
        measure_value!(),
        "measure(value,0);return value};"
    ),
    Finite => include_str!("finite.js"),
    Data => include_str!("dataset.js"),
    Date => include_str!("format-date.js"),
    Day => include_str!("format-day.js"),
    FormatNumber => concat!(
        "function $formatNumber(n,s,c){if(!Number.isFinite(n))return '';",
        "const o=s==='compact'?{notation:'compact'}:s==='currency'?{style:'currency',currency:c||'USD'}:s==='percent'?{style:'percent'}:typeof c==='number'?{minimumFractionDigits:c,maximumFractionDigits:c}:{};",
        "return new Intl.NumberFormat('en-US',o).format(n);}",
    ),
    Texts => "",
    SelectIds => include_str!("select-ids.js"),
    DynCss => "",
    Functions => "",
}

impl Helper {
    pub(crate) const fn measure_value() -> &'static str {
        measure_value!()
    }

    pub(crate) fn require(self, plan: &Plan) {
        let bits = &plan.facts.expr_helpers;
        bits.set(bits.get().with(self));
    }

    pub(crate) fn needed(self, plan: &Plan) -> bool {
        plan.facts.expr_helpers.get().has(self)
    }
}

pub(crate) fn function_helper(f: Stdlib) -> Option<Helper> {
    match f {
        Stdlib::Slice => Some(Helper::Slice),
        Stdlib::ParseNumber => Some(Helper::Number),
        Stdlib::ToFixed => Some(Helper::Fixed),
        Stdlib::FormatNumber => Some(Helper::Decimal),
        Stdlib::Range => Some(Helper::Range),
        Stdlib::FormatTime => Some(Helper::Time),
        Stdlib::FormatDate => Some(Helper::Date),
        Stdlib::FormatDay => Some(Helper::Day),
        Stdlib::SortBy => Some(Helper::Sort),
        Stdlib::EscapeHtml => Some(Helper::EscapeHtml),
        _ => None,
    }
}

#[derive(Clone, Copy, Default)]
pub(crate) struct Helpers {
    bits: u32,
    mapped: bool,
}

impl Helpers {
    pub(crate) fn with(mut self, helper: Helper) -> Self {
        use Helper::*;
        self.bits |= 1 << helper as u8;
        match helper {
            Parsed => self.with(Number),
            CheckedConcat | CheckedText => self.with(StringExtent),
            Day => self.with(Date).with(Time),
            _ => self,
        }
    }

    pub(crate) fn with_mapped_range(mut self) -> Self {
        self.mapped = true;
        self.with(Helper::Range)
    }

    fn has(self, helper: Helper) -> bool {
        self.bits & (1 << helper as u8) != 0
    }

    pub(crate) fn union(self, other: Self) -> Self {
        Self {
            bits: self.bits | other.bits,
            mapped: self.mapped || other.mapped,
        }
    }

    pub(crate) fn definitions(
        self,
        plan: Option<&Plan>,
        census: Option<&crate::census::Census>,
        development: bool,
        has_equality: bool,
    ) -> Checked<String> {
        use Helper::*;
        let selected = if self.has(Parsed) {
            self.with(Number)
        } else {
            self
        };
        let selected = if selected.has(CheckedConcat) || selected.has(CheckedText) {
            selected.with(StringExtent)
        } else {
            selected
        };
        let fn_defs = if selected.has(Functions) {
            if let Some(plan) = plan {
                Some(functions_helper_body(plan)?)
            } else {
                None
            }
        } else {
            None
        };
        let selected = if let Some(plan) = plan {
            let extra = plan.facts.expr_helpers.get();
            let s = selected.union(extra);
            let s = if s.has(Parsed) { s.with(Number) } else { s };
            if s.has(CheckedConcat) || s.has(CheckedText) { s.with(StringExtent) } else { s }
        } else {
            selected
        };
        let mut definitions = String::new();
        for &helper in Helper::ALL {
            if !selected.has(helper) || matches!(helper, Functions) {
                continue;
            }
            match helper {
                Data => definitions.push_str(&super::dataset::definitions()),
                Range => {
                    let limited = self.has(RangeLimit);
                    if limited {
                        definitions.push_str(&format!(
                            "const $rangeLimit={};",
                            exact_plan::bytecode::MAX_LIST_STEPS
                        ));
                    }
                    definitions.push_str(range_source(self.mapped, limited));
                }
                RangeLimit => (),
                EscapeHtml => definitions.push_str(&format!(
                    "const $htmlLimit={};{}",
                    exact_plan::strings::MAX_STRING,
                    EscapeHtml.source(),
                )),
                Equal if has_equality => (),
                Number if development => {
                    definitions.push_str(&crate::turn_work::number(Number.source())?)
                }
                Texts => {
                    if let Some(plan) = plan {
                        definitions.push_str(&texts_helper_body(plan));
                    }
                }
                DynCss => {
                    if let Some(plan) = plan {
                        definitions.push_str(&dyn_css_helper_body(plan, census));
                    }
                }
                Functions => (),
                _ => definitions.push_str(helper.source()),
            }
        }
        if let Some(defs) = fn_defs {
            definitions.push_str(&defs);
        }
        Ok(definitions)
    }
}

fn concat_limit() -> &'static str {
    concat!(
        "const $fits=(a,b,limit)=>{const length=a.length+b.length;",
        "if(length*3<=limit)return true;if(length>limit)return false;",
        "let bytes=0;for(const s of [a,b])for(const c of s){const n=c.codePointAt(0);",
        "bytes+=n<128?1:n<2048?2:n<65536?3:4;if(bytes>limit)return false}return true};",
    )
}

pub(crate) fn concat_fits(left: &str, right: &str) -> String {
    format!("$fits({left},{right},{})", exact_plan::strings::MAX_STRING)
}

fn texts_helper_body(plan: &Plan) -> String {
    let mut tables = String::from("const $textsRaw={");
    for (li, row) in plan.locales.iter().enumerate() {
        if li > 0 {
            tables.push(',');
        }
        tables.push_str(&crate::resource::quote(plan.str(row.name)));
        tables.push(':');
        let slice = &plan.texts[row.texts.start as usize..][..row.texts.len as usize];
        let mut loc_json = String::from("{");
        for (ti, t) in slice.iter().enumerate() {
            if ti > 0 {
                loc_json.push(',');
            }
            loc_json.push_str(&serde_json::to_string(plan.str(t.key)).unwrap());
            loc_json.push(':');
            loc_json.push_str(&serde_json::to_string(plan.str(t.text)).unwrap());
        }
        loc_json.push('}');
        tables.push_str(&crate::resource::quote(&loc_json));
    }
    let base = plan
        .locales
        .first()
        .map(|row| crate::resource::quote(plan.str(row.name)))
        .unwrap_or_else(|| r#""""#.into());
    tables.push_str(&format!(
        concat!(
            "}};const $texts=Object.assign(Object.create(null),globalThis.__exactTexts||{{}});",
            "globalThis.__exactTextsLoad=(l,t)=>{{$texts[l]=t;if(typeof turn==='function')turn(()=>{{}});}};",
            "function $tl(l){{if(!l)return {{}};if(l in $texts)return $texts[l];const r=$textsRaw[l];if(r)return $texts[l]=JSON.parse(r);",
            "if(typeof $textsUrls!=='undefined'&&$textsUrls[l]){{$texts[l]={{}};const s=document.createElement('script');s.src=$textsUrls[l];s.onerror=()=>{{delete $texts[l];}};document.head.appendChild(s);return $texts[l];}}return {{}};}}",
            "function $t(loc,key,args){{const tbl=$tl(loc);",
            "let s=tbl[key]??$tl({base})[key]??key;",
            "if(args&&args.length){{const m=Object.create(null);for(let i=0;i+1<args.length;i+=2)m[args[i]]=args[i+1];",
            r#"s=s.replace(/\{{([\s\S]*?)\}}/g,(raw,expr)=>{{const k=expr.trim().replace(/^\$/,'');return k in m?m[k]:raw;}});}}"#,
            "return s;}}"
        ),
        base = base
    ));
    tables
}

fn dyn_css_helper_body(plan: &Plan, census: Option<&crate::census::Census>) -> String {
    let namespace = census
        .and_then(|c| c.fragment_mode.as_deref())
        .unwrap_or("--exact-mode-");
    let literal_window = census.is_some_and(|c| c.literal_window.is_some());
    let mut tokens = String::from("const $theme={");
    let mut first = true;
    for (ti, row) in plan.theme.iter().enumerate() {
        let name = plan.str(row.name);
        if row.slices.len == 0 {
            continue;
        }
        let val = if row.slices.len > 1 {
            let var_name = if literal_window && ti == 0 {
                namespace.to_owned()
            } else {
                format!("{namespace}{ti}")
            };
            // Only reference the bare variable when mode_css defines it (selector ends
            // with `]` without a compound or font-longhand suffix).
            let has_var = census.is_some_and(|c| {
                c.mode_css
                    .keys()
                    .any(|(sel, tok)| *tok == ti && sel.ends_with(']'))
            });
            if has_var {
                format!("var({var_name})")
            } else {
                plan.str(plan.theme_slices[row.slices.start as usize].value)
                    .to_owned()
            }
        } else {
            plan.str(plan.theme_slices[row.slices.start as usize].value)
                .to_owned()
        };
        if !first {
            tokens.push(',');
        }
        first = false;
        tokens.push_str(&crate::resource::quote(name));
        tokens.push(':');
        tokens.push_str(&crate::resource::quote(&val));
    }
    tokens.push_str(concat!(
        "};function $css(prop,v,kind){",
        "if(v==null||v===''||v===false)return '';",
        "if(typeof v==='number'){if(!Number.isFinite(v))return '';return prop+':'+(kind===2&&v!==0?v+'px':v)+';';}",
        "let s=String(v).trim();if(!s)return '';",
        "if(kind===1){if(s in $theme)s=$theme[s];else if(s.startsWith('var(--')&&s.endsWith(')')){const k=s.slice(6,-1);if(k in $theme)s=$theme[k];}}",
        "if(/[;{}<>]/.test(s))return '';",
        "return prop+':'+s+';';}"
    ));
    tokens
}


fn functions_helper_body(plan: &Plan) -> Checked<String> {
    let mut out = String::new();
    for (idx, row) in plan.functions.iter().enumerate() {
        let name = plan.str(row.name);
        if name == "iconSf" || name == "iconSfTable" {
            let params: Vec<String> = (0..row.arity).map(|i| format!("a{i}")).collect();
            let empty = if name == "iconSfTable" { "[]" } else { "\"\"" };
            out.push_str(&format!("function _fn{idx}({}){{return {empty}}}", params.join(",")));
            continue;
        }
        let mut scope = crate::expr::Scope::default();
        scope.fn_arity = usize::from(row.arity);
        let params: Vec<String> = (0..row.arity).map(|i| format!("a{i}")).collect();
        let body = crate::expr::lower(plan, row.body, &scope)?;
        out.push_str(&format!("function _fn{idx}({}){{return {body}}}", params.join(",")));
    }
    Ok(out)
}

pub(crate) fn checked_concat(left: &str, right: &str) -> String {
    format!(
        "$concat({left},{right},{})",
        exact_plan::strings::MAX_STRING
    )
}
