// Check the browser's parsed destination and never print a refused URL.
function outbound([method,title,text,raw]){
  if(method!=='openURL'&&navigator.userActivation?.isActive===false)return;
  try{
    const data={};
    if(title!=null)data.title=title;
    if(text!=null)data.text=text;
    if(raw!=null){
      if(!/^(https?:\/\/[^/]|\/(?!\/))/i.test(raw)||/[\\\u0000-\u0020\u007f]/.test(raw))return;
      const url=new URL(raw,location.href);
      if(!['https:','http:'].includes(url.protocol)||url.username||url.password)return;
      data.url=url.href;
    }
    if(method==='openURL'){
      if(data.url)window.open(data.url,'_blank','noopener,noreferrer');
    }else if(navigator.share&&(!navigator.canShare||navigator.canShare(data))){
      navigator.share(data).catch(()=>{});
    }
  }catch{}
}
