const resizeTargets=new WeakMap();
const elementResize=new ResizeObserver(entries=>{
  const due=[];
  for(const {target:node,borderBoxSize} of entries){
    const target=resizeTargets.get(node);
    if(!target||!r.contains(node))continue;
    const {inlineSize:width,blockSize:height}=borderBoxSize[0];
    if(target.width===width&&target.height===height)continue;
    due.push([target,node,width,height]);
  }
  if(!due.length)return;
  if(due.length===1||typeof batchTurn!=='function'){
    for(const [target,node,width,height]of due){target.width=width;target.height=height;target.run({target:node,width,height,stopPropagation(){}});}
  }else{
    setTimeout(()=>{if(!hidden&&r.isConnected)batchTurn(()=>{for(const [target,node,width,height]of due){if(r.contains(node)&&resizeTargets.get(node)===target){target.width=width;target.height=height;target.run({target:node,width,height,stopPropagation(){}});}}});},0);
  }
});
function observeElement(node,run){
  resizeTargets.set(node,{run});
  elementResize.observe(node,{box:'border-box'});
}
function retireResize(node){
  if(resizeTargets.delete(node))elementResize.unobserve(node);
}
